;;; termlisp-aldor.el --- Lower Aldor ABN trees to termlisp forms -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; Frontend for compiling Aldor source to Emacs Lisp.  Programs are
;; annotated with `aldor -Fabn'; the annotated tree is lowered to
;; termlisp surface forms (the intermediate representation), which
;; `termlisp-emit' translates to Emacs Lisp.
;;
;; Supported subset: top-level function and value definitions,
;; Integer/Boolean arithmetic (+ - * < <= > >= =), if-then-else,
;; recursion, integer/string/float literals, lambdas (also as
;; arguments), blocks with local declarations and `cond => value'
;; early exits, sequences, assignment to locals (lowered by
;; substitution), unary minus, List values (nil, cons, [a, b]
;; literals, first/rest/empty?), and Records/Unions: construction
;; ([a, b] typed by the exported bracket), field and tag projection
;; (r.a, u.tag), union case tests (u case tag), and field assignment
;; (r.a := v, lowering to a functional update of the local).  Type
;; direction comes from the syme's type/exporter sefos.  Loops:
;; while/for/repeat with segment and list iterators, `|' filters,
;; break and iterate.  A local mutated by a loop is lowered to a real
;; variable -- a Let binds its entry value around the loop and the
;; rest of the sequence -- so repeated updates stay correct under the
;; substitution model.  Assignment to parameters outside loops and
;; unsupported nodes are rejected with a node-tagged error.

;;; Code:

(require 'cl-lib)
(require 'pp)
(require 'termlisp-abn)
(require 'termlisp-aldor-parse)
(require 'termlisp-aldor-scope)
(require 'termlisp-types)
(require 'termlisp-resolve)
(require 'termlisp-verify)

(define-error 'termlisp-aldor-error "Aldor lowering error" 'termlisp-error)

(defcustom tl-aldor-program nil
  "Aldor compiler executable, or nil to search `exec-path'."
  :type '(choice (const :tag "Search exec-path" nil) file)
  :group 'termlisp)

(defcustom tl-aldor-fricas-dir
  (expand-file-name "~/.local/lib/fricas/target/x86_64-linux-gnu")
  "FriCAS target directory whose algebra/ holds the Aldor library."
  :type 'directory
  :group 'termlisp)

(defcustom tl-aldor-include "fricas"
  "Name of the Aldor header a program must include for Integer etc."
  :type 'string
  :group 'termlisp)

(defcustom tl-aldor-verbose nil
  "When non-nil, echo Aldor compiler output."
  :type 'boolean
  :group 'termlisp)

(defconst tl-aldor--ops
  '(("+" . +) ("-" . -) ("*" . *) ("/" . /)
    ("<" . <) ("<=" . <=) (">" . >) (">=" . >=)
    ("=" . eq) ("~=" . neq) ("~" . not)
    ("and" . and) ("or" . or)
    ("quo" . quo) ("gcd" . cl-gcd) ("^" . expt)
    ("prev" . tl-prev) ("next" . tl-next)
    ("factorial" . tl-factorial) ("choose" . tl-choose)
    ("explode" . tl-explode)
    ("copy" . tl-copy) ("sort!" . tl-sort!)
    ("nil?" . tl-pointer-null-p)
    ("#" . tl-length) ("char" . tl-char)
    ("open" . tl-open) ("close!" . tl-close!)
    ("read!" . tl-read!) ("write!" . tl-write!)
    ("reader" . tl-reader) ("lines" . tl-lines)
    ("substring" . tl-substring) ("concat" . tl-concat)
    ("rightTrim" . tl-right-trim) ("print" . tl-print)
    ("true" . True) ("false" . False)
    ("nil" . Nil) ("cons" . Cons))
  "Mapping from Aldor operator names to termlisp function names.")

(defvar tl-aldor--user-functions nil
  "Names the current program defines itself.
Such names shadow the builtin operator mapping of `tl-aldor--ops'.")

(defconst tl-aldor--reserved-fns '(<< empty? first rest)
  "Prelude names a program may redefine for a domain.
Their method definitions are renamed per definition site so the
prelude operator stays available at other call sites.")

(defconst tl-aldor--exact-domains '(Fraction Complex)
  "Aldor domains whose arithmetic uses the Calc exact layer.
`Integer', `DoubleFloat' and the machine integers stay native.")

(defconst tl-aldor--exact-op-map
  '((+ . tl-num-add) (- . tl-num-sub) (* . tl-num-mul)
    (/ . tl-num-div) (quo . tl-num-quo))
  "Exact-layer target for each overloaded operator in an exact domain.")

(defun tl-aldor--exact-op-target (name owner-name)
  "Return the Calc-backed target for operator NAME in domain OWNER-NAME.
Nil when OWNER-NAME is not an exact domain or NAME is not overloaded."
  (and (memq owner-name tl-aldor--exact-domains)
       (cdr (assq name tl-aldor--exact-op-map))))

(defvar tl-aldor--define-mangle nil
  "Alist mapping a definition's source position to a mangled name.")

(defvar tl-aldor--tuple-fns nil
  "Names of locally defined functions that return a tuple value.")

(defvar tl-aldor--reserved-def-params nil
  "Hash from a reserved name to its define parameter-node lists.
Used to resolve an overloaded operator by unifying the operand type
with the program's own signature versus the prelude one.")

(defvar tl-aldor--local-fn-results nil
  "Alist of locally defined function names to their result type sefo.")

(defun tl-aldor--scan-defines (abn node)
  "Record reserved-name definitions in NODE for per-site renaming."
  (when (and (consp node) (not (eq (car node) 'Id)))
    (when (eq (car node) 'Define)
      (let* ((decl (nth 1 node))
             (id (if (tl-abn-node-p decl 'Declare) (nth 1 decl) decl)))
        (when (tl-abn-node-p id 'Id)
          (let ((name (tl-abn-id-name id))
                (srcpos (tl-abn-id-srcpos id)))
            (when (and name (memq name tl-aldor--reserved-fns)
                       srcpos
                       (not (assoc srcpos tl-aldor--define-mangle)))
              (push (cons srcpos
                          (intern (format "%s$%d" name
                                          (length tl-aldor--define-mangle))))
                    tl-aldor--define-mangle))
            (when (and name (tl-abn-node-p decl 'Declare))
              (let* ((ty (tl-aldor--unwrap-type (nth 2 decl)))
                     (res (and (tl-abn-node-p ty 'Apply) (nth 3 ty))))
                (when res
                  (push (cons name res) tl-aldor--local-fn-results)
                  (when (tl-abn-node-p (tl-aldor--unwrap-type res) 'Comma)
                    (push name tl-aldor--tuple-fns)))
                ;; Reserved overloads: record the parameter type nodes so
                ;; a call site can be resolved by type unification.
                (when (and name (memq name tl-aldor--reserved-fns)
                           (tl-abn-node-p ty 'Apply)
                           (eq (tl-aldor--sefo-head-name abn ty) '->)
                           tl-aldor--reserved-def-params)
                  (let ((params (mapcar (lambda (p) (tl-aldor--sefo-to-type abn p))
                                        (tl-aldor--fun-param-types abn ty))))
                    (puthash name
                             (cons params (gethash name tl-aldor--reserved-def-params))
                             tl-aldor--reserved-def-params))))))))))
    (let ((tail (cdr node)))
      (while (consp tail)
        (when (consp (car tail))
           (tl-aldor--scan-defines abn (car tail)))
        (setq tail (cdr tail)))))

(defun tl-aldor--mangled-def (id)
  "Return the mangled name for a reserved-name definition Id ID.
A resolved call site carries the definition's source position on its
syme; a definition's own name carries it directly on the Id."
  (let* ((syme (tl-abn-id-syme id))
         (key (or (and syme (cdr (assq 'srcpos syme)))
                  (and id (tl-abn-id-srcpos id)))))
    (cdr (assoc key tl-aldor--define-mangle))))

;;; Domain and category environment
;;
;; A domain body is compiled once per instance.  Operations are renamed
;; `<op>$<instance>' so two domains may export the same names, and a
;; call is resolved through the source position recorded on its syme:
;; the definition's owner (a domain or a category) plus the imports and
;; the enclosing instance choose the target name.  Categories contribute
;; exports and `default' bodies; `extend' adds operations to the target
;; domain.  A parameterized domain is monomorphized once per distinct
;; argument list found in the program.

(cl-defstruct (tl-aldor-domain (:constructor tl-aldor-domain--make)
                               (:copier nil))
  "A domain or category definition collected from an ABN tree.
NAME is the Aldor name; PARAMS maps parameter names to constraints;
CATEGORY is the implemented or inherited category; CATEGORY-P is true
for a category; EXPORTS, DEFS and DEFAULTS are alists keyed by
operation name; EXTENSIONS lists `extend' definitions."
  name params category category-p exports defs defaults extensions imports)

(cl-defstruct (tl-aldor-instance (:constructor tl-aldor-instance--make)
                                 (:copier nil))
  "One monomorphic instance of a domain.
NAME is the mangled instance name, DOMAIN the source domain, ARGS the
list of type keys it was instantiated at, and OPS a hash from an
operation name to its emitted symbol."
  name domain args ops)

(defvar tl-aldor--domains nil
  "Hash from a domain or category name to its `tl-aldor-domain'.")
(defvar tl-aldor--def-owner nil
  "Hash from a definition source position to (OWNER . OPERATION).")
(defvar tl-aldor--instances nil
  "Hash from an instance key to its `tl-aldor-instance'.")
(defvar tl-aldor--instance-requests nil
  "Alist of (DOMAIN . TYPE-KEYS) instantiated by the program.")
(defvar tl-aldor--instance-env nil
  "Alist mapping a domain, category, or parameter to an instance.")
(defvar tl-aldor--import-env nil
  "Alist mapping an imported domain or category to an instance.")
(defvar tl-aldor--name-override nil
  "Alist from a definition source position to its emitted name.")
(defvar tl-aldor--positions nil
  "Hash from an emitted top-level name to its Aldor source position.")
(defvar tl-aldor--last-positions nil
  "The position table of the most recent `tl-aldor-lower' call.")
(defvar tl-aldor--current-abn nil
  "The `tl-abn' struct currently being lowered.
Syme exporter cells point at type sefos, so resolving an exported
operation's owner needs the sefo table of the tree being lowered.")

(defun tl-aldor--id-srcpos (id)
  "Return the source position of Id ID, from its syme or its own cell."
  (let ((syme (tl-abn-id-syme id)))
    (or (and syme (cdr (assq 'srcpos syme)))
        (tl-abn-id-srcpos id))))

(defun tl-aldor--define-id (node)
  "Return the name Id of a Define NODE, or nil."
  (let ((decl (nth 1 node)))
    (cond ((tl-abn-node-p decl 'Declare) (nth 1 decl))
          ((tl-abn-node-p decl 'Id) decl)
          (t nil))))

(defun tl-aldor--define-op-name (node)
  "Return the operation name defined by NODE, or nil."
  (let ((id (tl-aldor--define-id node)))
    (and (tl-abn-node-p id 'Id) (tl-abn-id-name id))))

(defun tl-aldor--define-srcpos (node)
  "Return the source position of the definition NODE, or nil."
  (let ((id (tl-aldor--define-id node)))
    (and (tl-abn-node-p id 'Id) (tl-aldor--id-srcpos id))))

(defun tl-aldor--decl-op-name (decl)
  "Return the operation name declared by DECL, or nil."
  (let ((id (and (tl-abn-node-p decl 'Declare) (nth 1 decl))))
    (and (tl-abn-node-p id 'Id) (tl-abn-id-name id))))

(defun tl-aldor--type-core (node)
  "Strip Lambda and Label wrappers from type value NODE."
  (let ((n node))
    (while (tl-abn-node-p n 'Lambda)
      (setq n (car (last (cdr n)))))
    (while (tl-abn-node-p n 'Label)
      (setq n (nth 2 n)))
    n))

(defun tl-aldor--type-kind (node)
  "Return the head tag of type value NODE after stripping wrappers."
  (car-safe (tl-aldor--type-core node)))

(defun tl-aldor--type-head (abn node)
  "Return the head name of type expression NODE, or nil.
ABN holds the resolved tables.
A `with' block names its base category; a bare Id names itself."
  (let ((n (tl-aldor--unwrap-type node)))
    (cond ((tl-abn-node-p n 'With)
           (tl-aldor--type-head abn (nth 1 n)))
          ((tl-abn-node-p n 'Apply)
           (tl-aldor--sefo-head-name abn n))
          ((tl-abn-node-p n 'Id)
           (tl-aldor--sefo-head-name abn n))
          (t nil))))

(defun tl-aldor--domain-param-decls (spec)
  "Return the individual parameter declarations in SPEC."
  (cond ((null spec) nil)
        ((tl-abn-node-p spec 'Comma) (cdr spec))
        (t (list spec))))

(defun tl-aldor--domain-arrow (abn ty)
  "Split declaration type TY into (PARAMS . RESULT).
ABN holds the resolved tables.
PARAMS is an alist of parameter name to constraint name; a curried
`->' application carries the parameters and the innermost result is
the `with' block or `Category'."
  (let (params)
    (while (and (tl-abn-node-p ty 'Apply)
                (eq (tl-aldor--sefo-head-name abn ty) '->)
                (>= (length ty) 4))
      (dolist (decl (tl-aldor--domain-param-decls (nth 2 ty)))
        (when (tl-abn-node-p decl 'Declare)
          (let ((pname (tl-abn-id-name (nth 1 decl)))
                (cname (tl-aldor--type-head abn (nth 2 decl))))
            (when pname
              (push (cons pname cname) params)))))
      (setq ty (nth 3 ty)))
    (cons (nreverse params) ty)))

(defun tl-aldor--type-elements (body)
  "Flatten the statement elements of a with/add BODY."
  (cond ((null body) nil)
        ((tl-abn-node-p body 'Sequence)
         (cl-mapcan #'tl-aldor--type-elements (cdr body)))
        (t (list body))))

(defun tl-aldor--body-imports (body)
  "Return the Import nodes directly visible in a domain BODY.
Imports written at the body level, including those under a top-level
`Local' or `Sequence', are visible to every method, so their bindings
join the instance environment.  Method-local imports stay local and
are handled by the statement lowering."
  (let (out)
    (cl-labels
        ((walk (el)
           (cond
            ((null el) nil)
            ((tl-abn-node-p el 'Import) (push el out))
            ((tl-abn-node-p el 'Local)
             (walk (nth 1 el)))
            ((tl-abn-node-p el 'Sequence)
             (dolist (child (cdr el)) (walk child))))))
      (dolist (el (tl-aldor--type-elements body))
        (walk el)))
    (nreverse out)))

(defun tl-aldor--with-parts (body)
  "Return (EXPORTS . DEFAULTS) declared by a `with' BODY.
EXPORTS are Declare nodes, DEFAULTS are Define nodes inside Default."
  (let (exports defaults)
    (dolist (el (tl-aldor--type-elements body))
      (cond ((tl-abn-node-p el 'Declare)
             (push el exports))
            ((tl-abn-node-p el 'Default)
             (dolist (d (tl-aldor--type-elements (nth 1 el)))
               (when (tl-abn-node-p d 'Define)
                 (push d defaults))))))
    (cons (nreverse exports) (nreverse defaults))))

(defun tl-aldor--add-defines (body &optional abn)
  "Return the Define nodes in an `add' BODY, including local ones.
A conditional `if T has C then { ... }' contributes the defines of the
branch its test selects.  ABN holds the resolved tables used to decide
the test; without it both branches are kept."
  (let (out)
    (cl-labels
        ((scan (el)
           (cond
            ((tl-abn-node-p el 'Define)
             (push el out))
            ((tl-abn-node-p el 'Local)
             (scan (nth 1 el)))
            ((tl-abn-node-p el 'Sequence)
             (dolist (child (cdr el))
               (scan child)))
            ((tl-abn-node-p el 'If)
             (let* ((cond-node (nth 1 el))
                    (test (if (tl-abn-node-p cond-node 'Test)
                              (nth 1 cond-node)
                            cond-node))
                    (then (nth 2 el))
                    (else (nth 3 el))
                    (value (and abn
                                (tl-abn-node-p test 'Has)
                                (tl-aldor--lower-has abn test))))
               (cond ((eq value 'False)
                      (when else (scan else)))
                     (t
                      (scan then)
                      (when else (scan else)))))))))
      (dolist (el (tl-aldor--type-elements body))
        (scan el))
      (nreverse out))))

(defun tl-aldor--parse-domain (abn node)
  "Return a `tl-aldor-domain' for type-level Define NODE, or nil.
ABN holds the resolved tables."
  (let* ((decl (nth 1 node))
         (value (nth 2 node))
         (kind (tl-aldor--type-kind value)))
    (when (and (tl-abn-node-p decl 'Declare)
               (tl-abn-node-p (nth 1 decl) 'Id)
               (memq kind '(With Add)))
      (let* ((id (nth 1 decl))
             (name (tl-abn-id-name id))
             (ty (nth 2 decl))
             (arrow (tl-aldor--domain-arrow abn ty))
             (params (car arrow))
             (result (cdr arrow))
             (category-p (eq kind 'With))
             (core (tl-aldor--type-core value))
             (body (nth 2 core))
             (parts (tl-aldor--with-parts body))
             (own-exports (if category-p
                              (car parts)
                            (car (tl-aldor--with-parts
                                  (and (tl-abn-node-p result 'With)
                                       (nth 2 result))))))
             (defaults (and category-p (cdr parts)))
             (category (if category-p
                           (let ((base (tl-aldor--type-head
                                        abn (nth 1 core))))
                             (unless (eq base 'Category) base))
                         (let ((base (tl-aldor--type-head abn result)))
                           (unless (eq base 'Category) base))))
             (defs (unless category-p (tl-aldor--add-defines body abn))))
        (when name
          (tl-aldor-domain--make
           :name name
           :params params
           :category category
           :category-p category-p
           :exports (mapcar (lambda (d) (cons (tl-aldor--decl-op-name d) d))
                            own-exports)
           :defs (mapcar (lambda (d) (cons (tl-aldor--define-op-name d) d))
                         defs)
           :defaults (mapcar (lambda (d) (cons (tl-aldor--define-op-name d) d))
                             defaults)
           :extensions nil
           :imports (tl-aldor--body-imports body)))))))

(defun tl-aldor--register-op (srcpos owner op)
  "Record that SRCPOS defines operation OP of OWNER."
  (when (and srcpos op)
    (puthash srcpos (cons owner op) tl-aldor--def-owner)))

(defun tl-aldor--register-domain (domain)
  "Register DOMAIN's definitions, defaults, and exports by source position."
  (let ((name (tl-aldor-domain-name domain)))
    (dolist (entry (append (tl-aldor-domain-defs domain)
                           (tl-aldor-domain-defaults domain)))
      (tl-aldor--register-op (tl-aldor--define-srcpos (cdr entry))
                             name (car entry)))
    (dolist (entry (tl-aldor-domain-exports domain))
      (let ((id (nth 1 (cdr entry))))
        (tl-aldor--register-op (and (tl-abn-node-p id 'Id)
                                    (tl-aldor--id-srcpos id))
                               name (car entry))))))

(defvar tl-aldor--extension-targets nil
  "Hash of domain names that only an `extend' introduces in this file.
Such a domain has no `Define' of its own; the extension supplies every
body, so it is lowered from the `Extend' node.")

(defun tl-aldor--register-extend (abn node)
  "Merge an `Extend' NODE into its target domain.
A target the file does not define gets a synthetic domain record so
its bodies still have an instance name and an operation environment."
  (let* ((def (nth 1 node))
         (target (and (tl-abn-node-p def 'Define)
                      (tl-aldor--define-op-name def)))
         (domain (and target (gethash target tl-aldor--domains))))
    (when (and target (null domain))
      (setq domain (tl-aldor-domain--make
                    :name target
                    :params nil
                    :category nil
                    :category-p nil
                    :exports nil
                    :defs nil
                    :defaults nil
                    :extensions nil
                    :imports (tl-aldor--body-imports
                              (tl-aldor--type-body (nth 2 def)))))
      (puthash target domain tl-aldor--domains)
      (puthash target t tl-aldor--extension-targets))
    (when domain
      (dolist (inner (tl-aldor--add-defines
                      (tl-aldor--type-body (nth 2 def)) abn))
        (let ((op (tl-aldor--define-op-name inner)))
          (when op
            (push (cons op inner) (tl-aldor-domain-extensions domain))
            (tl-aldor--register-op (tl-aldor--define-srcpos inner)
                                   target op)))))))

(defun tl-aldor--scan-domains (abn node)
  "Collect domain, category, and extension definitions in NODE.
ABN holds the resolved tables."
  (when (consp node)
    (cond
     ((eq (car node) 'Define)
      (let ((domain (tl-aldor--parse-domain abn node)))
        (when domain
          (puthash (tl-aldor-domain-name domain) domain tl-aldor--domains)
          (tl-aldor--register-domain domain))))
     ((eq (car node) 'Extend)
      (tl-aldor--register-extend abn node))
     (t
      (let ((tail (cdr node)))
        (while (consp tail)
          (when (consp (car tail))
            (tl-aldor--scan-domains abn (car tail)))
          (setq tail (cdr tail))))))))

(defun tl-aldor--type-key (abn node)
  "Return a stable key for type expression NODE, or nil.
ABN holds the resolved tables.
A bare type names itself; an application is a cons of its head name
and the keys of its arguments."
  (let ((n (tl-aldor--unwrap-type node)))
    (cond
     ((tl-abn-node-p n 'Id)
      (tl-aldor--sefo-head-name abn n))
     ((tl-abn-node-p n 'Apply)
      (let ((head (tl-aldor--sefo-head-name abn n)))
        (when head
          (let ((keys (mapcar (lambda (a) (tl-aldor--type-key abn a))
                              (cddr n))))
            (and (cl-every #'identity keys)
                 (cons head keys))))))
     (t nil))))

(defun tl-aldor--collect-instance-requests (abn node)
  "Record every application of a parameterized domain in NODE.
ABN holds the resolved tables."
  (when (consp node)
    (when (eq (car node) 'Apply)
      (let* ((head (nth 1 node))
             (name (and (tl-abn-node-p head 'Id) (tl-abn-id-name head)))
             (domain (and name (gethash name tl-aldor--domains))))
        (when (and domain (tl-aldor-domain-params domain))
          (let ((keys (mapcar (lambda (a) (tl-aldor--type-key abn a))
                              (cddr node))))
            (when (and (= (length keys) (length (tl-aldor-domain-params domain)))
                       (cl-every #'identity keys)
                       (not (assoc (cons name keys)
                                   tl-aldor--instance-requests)))
              (push (cons name keys) tl-aldor--instance-requests))))))
    (let ((tail (cdr node)))
      (while (consp tail)
        (when (consp (car tail))
          (tl-aldor--collect-instance-requests abn (car tail)))
        (setq tail (cdr tail))))))

(defun tl-aldor--key-name (key)
  "Render an instance type KEY as a name component."
  (cond ((symbolp key) (symbol-name key))
        ((consp key)
         (concat (symbol-name (car key)) "$"
                 (mapconcat #'tl-aldor--key-name (cdr key) "$")))
        (t "?")))

(defun tl-aldor--instance-name (domain args)
  "Return the mangled name of DOMAIN instantiated at ARGS."
  (if args
      (intern (concat (symbol-name (tl-aldor-domain-name domain))
                      "$" (mapconcat #'tl-aldor--key-name args "$")))
    (tl-aldor-domain-name domain)))

(defun tl-aldor--instance-for (domain args)
  "Return (creating if needed) the instance of DOMAIN at ARGS."
  (let* ((key (if args
                  (cons (tl-aldor-domain-name domain) args)
                (tl-aldor-domain-name domain)))
         (hit (gethash key tl-aldor--instances)))
    (or hit
        (let ((inst (tl-aldor-instance--make
                     :name (tl-aldor--instance-name domain args)
                     :domain (tl-aldor-domain-name domain)
                     :args args
                     :ops (make-hash-table :test #'equal))))
          (puthash key inst tl-aldor--instances)
          inst))))

(defun tl-aldor--def-param-count (def)
  "Return the declared parameter count of definition DEF, or nil.
The count distinguishes overloads of one operation name."
  (let* ((decl (nth 1 def))
         (type (and (tl-abn-node-p decl 'Declare) (nth 2 decl))))
    (when (and (tl-abn-node-p type 'Apply)
               (tl-abn-node-p (nth 1 type) 'Id)
               (memq (tl-abn-id-name (nth 1 type)) '(-> +->)))
      (let ((params (nth 2 type)))
        (cond ((tl-abn-node-p params 'Comma) (length (cdr params)))
              ((tl-abn-node-p params 'Nothing) 0)
              ((null params) 0)
              (t 1))))))

(defun tl-aldor--type-head-name (type)
  "Return the nominal head name of a type node TYPE, or nil.
Handles a bare name, an application, and a coercion wrapper."
  (cond
   ((tl-abn-node-p type 'Id) (tl-abn-id-name type))
   ((tl-abn-node-p type 'Apply)
    (tl-aldor--type-head-name (nth 1 type)))
   ((memq (car-safe type) '(Qualify PretendTo RestrictTo CoerceTo))
    (tl-aldor--type-head-name (nth 1 type)))
   (t nil)))

(defun tl-aldor--def-param-heads (def)
  "Return the nominal type names of definition DEF's parameters."
  (let* ((decl (nth 1 def))
         (type (and (tl-abn-node-p decl 'Declare) (nth 2 decl))))
    (when (and (tl-abn-node-p type 'Apply)
               (tl-abn-node-p (nth 1 type) 'Id)
               (memq (tl-abn-id-name (nth 1 type)) '(-> +->)))
      (let ((params (nth 2 type)))
        (mapcar (lambda (p)
                  (tl-aldor--type-head-name
                   (if (tl-abn-node-p p 'Declare) (nth 2 p) p)))
                (cond ((tl-abn-node-p params 'Comma) (cdr params))
                      ((tl-abn-node-p params 'Nothing) nil)
                      ((null params) nil)
                      (t (list params))))))))

(defun tl-aldor--type-node-key (type &optional abn)
  "Return a parameter-matching key for the type node TYPE.
Most types reduce to their nominal head name.  An `Enumeration'
type keeps the literal name that indexes it, so the overloads of a
bracket constructor for `'l' and `'t' remain distinguishable."
  (let ((head (if abn
                  (tl-aldor--sefo-head-name abn type)
                (tl-aldor--type-head-name type))))
    (when (eq head '%)
      (setq head (or (tl-aldor--self-domain-name '%) '%)))
    (if (eq head 'Enumeration)
        (let* ((declares (tl-aldor--sefo-declares type))
               (decl (car declares))
               (id (and (tl-abn-node-p decl 'Declare) (nth 1 decl)))
               (literal (and (tl-abn-node-p id 'Id)
                             (tl-abn-id-name id))))
          (if literal (cons 'Enumeration literal) head))
      head)))

(defun tl-aldor--def-param-keys (def)
  "Return the parameter-matching keys of definition DEF."
  (let* ((decl (nth 1 def))
         (type (and (tl-abn-node-p decl 'Declare) (nth 2 decl))))
    (when (and (tl-abn-node-p type 'Apply)
               (tl-abn-node-p (nth 1 type) 'Id)
               (memq (tl-abn-id-name (nth 1 type)) '(-> +->)))
      (let ((params (nth 2 type)))
        (mapcar (lambda (p)
                  (tl-aldor--type-node-key
                   (if (tl-abn-node-p p 'Declare) (nth 2 p) p)))
                (cond ((tl-abn-node-p params 'Comma) (cdr params))
                      ((tl-abn-node-p params 'Nothing) nil)
                      ((null params) nil)
                      (t (list params))))))))

(defun tl-aldor--def-result-head (def &optional inst)
  "Return the nominal result type name of definition DEF.
A `%' result names INST's own domain when INST is given."
  (let* ((decl (nth 1 def))
         (type (and (tl-abn-node-p decl 'Declare) (nth 2 decl))))
    (when (and (tl-abn-node-p type 'Apply)
               (tl-abn-node-p (nth 1 type) 'Id)
               (memq (tl-abn-id-name (nth 1 type)) '(-> +->)))
      (let ((head (tl-aldor--type-head-name (nth 3 type))))
        (if (and head (eq head '%) inst)
            (tl-aldor-instance-domain inst)
          head)))))

(defun tl-aldor--result-match-p (inst def result-name)
  "Return non-nil when INST's DEF result matches the expected RESULT-NAME."
  (and result-name
       (let ((head (tl-aldor--def-result-head def inst)))
         (and head (tl-aldor--key-name-eq head result-name)))))

(defun tl-aldor--instance-accepts-arity-p (inst op arity)
  "Return non-nil when INST's OP can take ARITY arguments.
A prelude operator the domain does not really define at this arity --
a binary minus where the body only has a unary method, say -- must not
capture the call, so the prelude operator stays available.  The same
holds for a domain method shadowed by a nested local of the same name:
`read()' inside a domain that also exports `read(rdr, cased)' belongs
to the local definition, so a mismatched method must not capture it."
  (or (null arity)
      (let* ((domain (and tl-aldor--domains
                          (gethash (tl-aldor-instance-domain inst)
                                   tl-aldor--domains)))
             (defs (and domain (tl-aldor--domain-op-defs domain op)))
             (counts (delq nil (mapcar #'tl-aldor--def-param-count defs))))
        (or (null counts) (memql arity counts)))))

(defun tl-aldor--key-name-eq (a b)
  "Return non-nil when type names A and B denote the same name."
  (let ((a (if (consp a) (car a) a))
        (b (if (consp b) (car b) b)))
    (and a b (eq a b))))

(defun tl-aldor--def-arg-score (inst def arg-types)
  "Score how well DEF of INST matches the actual ARG-TYPES.
A parameter declared `%' names the instance's own domain, so it only
matches an argument of that domain.  A type parameter is a wildcard.
Nil means the definition cannot apply; a higher score is more exact."
  (let* ((heads (tl-aldor--def-param-keys def))
         (domain-name (tl-aldor-instance-domain inst))
         (params (let ((domain (and tl-aldor--domains
                                    (gethash domain-name tl-aldor--domains))))
                   (mapcar #'car (and domain (tl-aldor-domain-params domain)))))
         (score 0)
         (ok t))
    (when (and arg-types (= (length heads) (length arg-types)))
      (cl-loop for head in heads
               for actual in arg-types
               do (let ((actual (if (tl-aldor--key-name-eq actual '%)
                                    domain-name
                                  actual)))
                    (cond
                     ((null actual) nil)
                     ((eq head '%)
                      (if (tl-aldor--key-name-eq actual domain-name)
                          (setq score (+ score 3))
                        (setq ok nil)))
                     ((and (symbolp head) (memq head params))
                      (setq score (1+ score)))
                     ((tl-aldor--key-name-eq head actual)
                      ;; When both sides carry an enumeration literal,
                      ;; it must agree; a mismatch rejects the overload.
                      (if (and (consp head) (consp actual))
                          (if (eq (cdr head) (cdr actual))
                              (setq score (+ score 4))
                            (setq ok nil))
                        (setq score (+ score 3))))
                     (t (setq ok nil))))))
    (and ok score)))

(defun tl-aldor--instance-op (inst op &optional src arity param-name arg-types
                                           result-name)
  "Return the emitted symbol for OP in INST.
A domain may define one name at several arities (unary and binary
minus, say).  ARITY, the number of arguments at a call site,
PARAM-NAME, the nominal type of the first argument, and ARG-TYPES, the
nominal types of every argument, select the matching overload; SRC, a
definition source position, is a last hint.  With none, the last
definition wins, which is what a call site whose syme was erased can
see."
  (let* ((domain (and tl-aldor--domains
                      (gethash (tl-aldor-instance-domain inst)
                               tl-aldor--domains)))
         (defs (and domain (tl-aldor--domain-op-defs domain op)))
         (multi (cdr defs))
         (arity-matches
          (and multi arity
               (cl-loop for def in defs
                        for i from 0
                        when (eql (tl-aldor--def-param-count def) arity)
                        collect i)))
         (type-matches
          (and arity-matches param-name
               (cl-loop for i in arity-matches
                        for heads = (tl-aldor--def-param-heads (nth i defs))
                        when (equal (car heads) param-name)
                        collect i)))
         (score-matches
          (and multi arg-types
               (cl-loop for i in (or arity-matches
                                     (number-sequence 0 (1- (length defs))))
                        for def = (nth i defs)
                        for base = (tl-aldor--def-arg-score inst def arg-types)
                        for score = (and base
                                         (+ (* base 2)
                                            (if (tl-aldor--result-match-p
                                                 inst def result-name)
                                                1 0)))
                        when score collect (cons i score))))
         (best-score (and score-matches
                          (cl-loop for cell in score-matches
                                   maximize (cdr cell))))
         (by-src (and multi src
                      (cl-position-if
                       (lambda (def)
                         (equal (tl-aldor--define-srcpos def) src))
                       defs)))
         (best-matches
          (and score-matches best-score
               (cl-remove-if-not (lambda (cell) (= (cdr cell) best-score))
                                 score-matches)))
         (idx (cond ((and best-matches (= (length best-matches) 1))
                     (caar best-matches))
                    ((and type-matches (= (length type-matches) 1))
                     (car type-matches))
                    ;; A known definition source position beats a tie
                    ;; between equally scored overloads whose argument
                    ;; types fail to distinguish them (or are unknown).
                    (by-src by-src)
                    ((and arity-matches (= (length arity-matches) 1))
                     (car arity-matches))
                    (best-matches (caar best-matches))
                    (type-matches (car (last type-matches)))
                    (arity-matches (car (last arity-matches)))
                    (multi (1- (length defs)))))
         (key (if multi (cons op idx) op)))
    (or (gethash key (tl-aldor-instance-ops inst))
        (let ((symbol (intern (format "%s$%s%s"
                                      op
                                      (tl-aldor-instance-name inst)
                                      (if multi
                                          (format "$%d" idx)
                                        "")))))
          (puthash key symbol (tl-aldor-instance-ops inst))
          symbol))))

(defun tl-aldor--instance-def-name (inst op def)
  "Return the emitted name of definition DEF of operation OP in INST.
A domain may define one name at several arities or operand types, and
the position of DEF among those definitions picks the overload, the
same index a call site chooses with `tl-aldor--instance-op'."
  (let* ((domain (and tl-aldor--domains
                      (gethash (tl-aldor-instance-domain inst)
                               tl-aldor--domains)))
         (defs (and domain (tl-aldor--domain-op-defs domain op)))
         (multi (cdr defs))
         (idx (and multi (cl-position def defs :test #'eq)))
         (key (if multi (cons op idx) op)))
    (or (gethash key (tl-aldor-instance-ops inst))
        (let ((symbol (intern (format "%s$%s%s"
                                      op
                                      (tl-aldor-instance-name inst)
                                      (if multi
                                          (format "$%d" idx)
                                        "")))))
          (puthash key symbol (tl-aldor-instance-ops inst))
          symbol))))


(defun tl-aldor--instance-for-key (key)
  "Resolve a type KEY to an instance when it names a known domain."
  (cond
   ((symbolp key)
    (let ((domain (and tl-aldor--domains (gethash key tl-aldor--domains))))
      (if (and domain (null (tl-aldor-domain-params domain)))
          (tl-aldor--instance-for domain nil)
        key)))
   ((consp key)
    (let ((domain (and tl-aldor--domains
                       (gethash (car key) tl-aldor--domains))))
      (if domain
          (tl-aldor--instance-for domain (cdr key))
        key)))
   (t key)))

(defun tl-aldor--category-chain (domain)
  "Return DOMAIN's category names, nearest first."
  (let ((seen nil) (cat (tl-aldor-domain-category domain)) out)
    (while (and cat (not (memq cat seen)))
      (push cat seen)
      (push cat out)
      (let ((parent (gethash cat tl-aldor--domains)))
        (setq cat (and parent (tl-aldor-domain-category parent)))))
    (nreverse out)))

(defun tl-aldor--instance-env-for (domain inst)
  "Return the operation environment for INST of DOMAIN."
  (let (env)
    (dolist (cat (tl-aldor--category-chain domain))
      (push (cons cat inst) env))
    (push (cons (tl-aldor-domain-name domain) inst) env)
    ;; Inside a domain body `%' names the domain itself, so a value of
    ;; type `%' can resolve `apply' and `set!' the way a named type does.
    (push (cons '% inst) env)
    (cl-loop for (param . constraint) in (tl-aldor-domain-params domain)
             for key in (tl-aldor-instance-args inst)
             do (let ((target (tl-aldor--instance-for-key key)))
                  (push (cons param target) env)
                  (when constraint
                    (push (cons constraint target) env))))
    env))

(defun tl-aldor--self-domain-name (name)
  "Return the domain NAME denotes inside a compiling domain body.
The self type `%' names the current instance's domain, so an array
or field test sees the domain's own name the way the reference
lowerer does."
  (if (eq name '%)
      (let ((inst (or (cdr (assq '% tl-aldor--instance-env))
                      (cdr (assq '% tl-aldor--import-env)))))
        (if (tl-aldor-instance-p inst)
            (tl-aldor-instance-domain inst)
          name))
    name))

(defun tl-aldor--import-bindings (abn node)
  "Return the environment bindings introduced by Import NODE.
ABN holds the resolved tables."
  (let ((target (car (last node))))
    (cond
     ((tl-abn-node-p target 'Comma)
      (cl-mapcan (lambda (item) (tl-aldor--import-binding abn item))
                 (cdr target)))
     (t (tl-aldor--import-binding abn target)))))

(defun tl-aldor--import-binding (abn target)
  "Return bindings for one imported domain expression TARGET.
ABN holds the resolved tables."
  (let* ((app (tl-aldor--type-key abn target))
         (name (if (consp app) (car app) app))
         (keys (and (consp app) (cdr app)))
         (domain (and name (gethash name tl-aldor--domains))))
    (cond
     ((null name) nil)
     (domain
      (let* ((inst (if (tl-aldor-domain-params domain)
                       (tl-aldor--instance-for domain keys)
                     (tl-aldor--instance-for domain nil)))
             (env (list (cons name inst))))
        (dolist (cat (tl-aldor--category-chain domain))
          (push (cons cat inst) env))
        (cl-loop for (param . constraint) in (tl-aldor-domain-params domain)
                 for key in keys
                 do (let ((bound (tl-aldor--instance-for-key key)))
                      (push (cons param bound) env)
                      (when constraint
                        (push (cons constraint bound) env))))
        env))
     (t (list (cons name name))))))

(defun tl-aldor--owner-instance (owner)
  "Return the instance OWNER denotes in the current context, or nil."
  (or (cdr (assq owner tl-aldor--instance-env))
      (cdr (assq owner tl-aldor--import-env))
      ;; An operation of a domain defined in this file may be called
      ;; without importing it, through the static type of an operand.
      ;; A parameterless domain has exactly one instance, which the
      ;; program lowers.
      (let ((domain (and owner tl-aldor--domains
                         (gethash owner tl-aldor--domains))))
        (and domain
             (not (tl-aldor-domain-category-p domain))
             (null (tl-aldor-domain-params domain))
             (tl-aldor--instance-for domain nil)))))

(defun tl-aldor--resolve-owner (owner op &optional src arity param-name arg-types
                                      result-name)
  "Return the emitted name of OP owned by OWNER in the current context.
SRC, ARITY, PARAM-NAME and ARG-TYPES select one overload of OP when
OWNER defines several."
  (let ((inst (tl-aldor--owner-instance owner)))
    (cond ((tl-aldor-instance-p inst)
           (and (tl-aldor--instance-has-op-p inst op)
                (tl-aldor--instance-accepts-arity-p inst op arity)
                (tl-aldor--instance-op inst op src arity param-name
                                       arg-types result-name)))
          ((and (symbolp inst) (not (eq inst owner)))
           op)
          (t nil))))

(defun tl-aldor--instance-has-op-p (inst op)
  "Non-nil when INST's domain defines or inherits operation OP."
  (let ((domain (and (tl-aldor-instance-p inst)
                     (gethash (tl-aldor-instance-domain inst)
                              tl-aldor--domains))))
    (and domain (assq op (tl-aldor--domain-operations domain)))))

(defun tl-aldor--instance-op-score (inst op arity arg-types &optional result-name)
  "Return the best parameter match score for OP of INST, or nil.
Nil means the instance has no definition of OP at ARITY; a definition
whose parameters contradict ARG-TYPES contributes no score.  A
definition whose result matches RESULT-NAME breaks parameter-score
ties, so an expected type selects between overloaded domains."
  (let* ((domain (and (tl-aldor-instance-p inst)
                      (gethash (tl-aldor-instance-domain inst)
                               tl-aldor--domains)))
         (defs (and domain (tl-aldor--domain-op-defs domain op))))
    (when (and defs (tl-aldor--instance-accepts-arity-p inst op arity))
      (let ((best nil))
        (dolist (def defs)
          (when (or (null arity)
                    (eql (tl-aldor--def-param-count def) arity))
            (let ((base (if arg-types
                            (tl-aldor--def-arg-score inst def arg-types)
                          0)))
              (when base
                (let ((score (+ (* base 2)
                                (if (tl-aldor--result-match-p
                                     inst def result-name)
                                    1 0))))
                  (when (or (null best) (> score best))
                    (setq best score)))))))
        best))))

(defun tl-aldor--name-instance (name &optional arity arg-types result-name)
  "Return the visible instance whose OP best matches NAME.
ARITY and ARG-TYPES choose between instances that all provide NAME.
RESULT-NAME, when given, names the static result type of the call: a
conversion such as `char' may be provided by the domain it returns,
even when that domain is not imported at the call site."
  (when name
    (let ((best nil) (best-score nil))
      (dolist (binding (append tl-aldor--instance-env
                               tl-aldor--import-env))
        (let ((inst (cdr binding)))
          (when (and (tl-aldor-instance-p inst)
                     (tl-aldor--instance-has-op-p inst name)
                     (tl-aldor--instance-accepts-arity-p inst name arity))
            (let ((score (tl-aldor--instance-op-score
                          inst name arity arg-types result-name)))
              (when (or (null best)
                        (and score
                             (or (null best-score)
                                 (> score best-score))))
                (setq best inst best-score score))))))
      (or best
          (let ((domain (and result-name
                             tl-aldor--domains
                             (gethash result-name tl-aldor--domains))))
            (when (and domain
                       (not (tl-aldor-domain-category-p domain))
                       ;; A parameterized domain needs its argument
                       ;; list; a bare result type does not supply it.
                       (null (tl-aldor-domain-params domain)))
              (let ((inst (tl-aldor--instance-for domain nil)))
                (when (and (tl-aldor-instance-p inst)
                           (tl-aldor--instance-has-op-p inst name)
                           (tl-aldor--instance-accepts-arity-p
                            inst name arity))
                  inst))))
          ;; A domain the file defines but does not import can still be
          ;; the only provider of a name, as `char' in `coerce to
          ;; Character'.  A name several domains provide (`=') is left
          ;; to the ordinary prelude/imported resolution.
          (let ((candidates nil))
            (when tl-aldor--domains
              (maphash
               (lambda (_domain inst)
                 (when (tl-aldor-instance-p inst)
                   (let ((domain (gethash (tl-aldor-instance-domain inst)
                                          tl-aldor--domains)))
                     (when (and domain
                                (not (tl-aldor-domain-category-p domain))
                                (null (tl-aldor-domain-params domain))
                                (tl-aldor--instance-has-op-p inst name)
                                (tl-aldor--instance-accepts-arity-p
                                 inst name arity))
                       (push inst candidates)))))
               tl-aldor--instances))
            (when (= (length candidates) 1)
              (car candidates)))))))

(defun tl-aldor--name-target (name &optional arity param-name arg-types
                                   result-name)
  "Resolve operation NAME through the innermost visible instance.
The instance environment comes first, then the imports.  ARITY,
PARAM-NAME and ARG-TYPES choose an overload; when ARG-TYPES is given,
the instance whose parameters best match the actual argument types
wins, so an operand of another domain selects that domain's method.
RESULT-NAME, the static result type, selects the domain a conversion
returns when no visible instance provides NAME."
  (let ((inst (tl-aldor--name-instance name arity arg-types result-name)))
    (and inst
         (tl-aldor--instance-op inst name nil arity param-name arg-types
                                result-name))))

(defun tl-aldor--op-target (id &optional arity param-name arg-types
                               result-name)
  "Return the emitted operation name for Id ID, or nil.
ARITY, PARAM-NAME and ARG-TYPES, when known, choose among overloads of
one operation name.  The name is resolved through the definition
source position carried by ID's syme and the current instance and
import environments.  An id whose syme the compiler erased (a call
made visible by `import from') falls back to the innermost imported
instance that provides its name.  With argument types, a candidate
whose parameters match them better than the syme's definition wins,
so a binary operator whose operand belongs to another domain selects
that domain's method.  RESULT-NAME, the static result type, lets a
conversion such as `char' find the domain it returns."
  (when (and tl-aldor--domains (tl-abn-node-p id 'Id))
    (let* ((src (tl-aldor--id-srcpos id))
           (syme (tl-abn-id-syme id))
           (owner (or (and src (gethash src tl-aldor--def-owner))
                      (let ((domain (and syme (cdr (assq 'domain syme)))))
                        (and domain
                             (cons domain (tl-abn-id-name id))))
                      ;; A reference ABN names an imported operation's
                      ;; exporting domain through the syme's exporter
                      ;; sefo (`exporter ref . N'); the built-in scope
                      ;; pass already writes the same domain directly.
                      (let* ((sefo (and syme tl-aldor--current-abn
                                        (tl-aldor--syme-owner-sefo
                                         tl-aldor--current-abn syme)))
                             (domain (and sefo
                                          (tl-aldor--sefo-head-name
                                           tl-aldor--current-abn sefo))))
                        (and domain
                             (cons domain (tl-abn-id-name id))))))
           (resolved (and owner
                          (tl-aldor--resolve-owner (car owner) (cdr owner)
                                                   src arity param-name
                                                   arg-types result-name)))
           (fallback (tl-aldor--name-target (tl-abn-id-name id)
                                            arity param-name arg-types
                                            result-name))
           (resolved-score
            (and arg-types owner resolved
                 (let ((inst (tl-aldor--owner-instance (car owner))))
                   (and (tl-aldor-instance-p inst)
                        (tl-aldor--instance-op-score
                         inst (cdr owner) arity arg-types result-name)))))
           (fallback-score
            (and arg-types fallback
                 (let ((best -1))
                   (dolist (binding (append tl-aldor--instance-env
                                            tl-aldor--import-env))
                     (let* ((inst (cdr binding))
                            (score (and (tl-aldor-instance-p inst)
                                        (eq (tl-aldor--instance-op
                                             inst (tl-abn-id-name id)
                                             nil arity param-name arg-types
                                             result-name)
                                            fallback)
                                        (tl-aldor--instance-op-score
                                         inst (tl-abn-id-name id)
                                         arity arg-types result-name))))
                       (when (and score (> score best)) (setq best score))))
                   (and (>= best 0) best)))))
      ;; A definition whose source position names the call site need not
      ;; match the actual argument types: inside an extension the call's
      ;; operator name shares the source position of the extension method
      ;; that defines it.  When the resolved owner's parameters contradict
      ;; the arguments, the overloaded fallback selected by ARG-TYPES wins.
      (cond
       ((and fallback fallback-score
             (or (null resolved-score)
                 (> fallback-score resolved-score)))
        fallback)
       ((and arg-types (null resolved-score))
        nil)
       (t (or resolved fallback))))))

(defun tl-aldor--member-selection-p (node)
  "Return non-nil when NODE is `(Apply DOMAIN OP)' selecting OP.
The parser spells `D.op' as an Apply of the domain expression to an
Id operation.  A call keeps the selection as its head, so a nested
application `(Apply (Apply D op) arg)' is an application of the
selected value, not a selection of `arg' from `D.op'."
  (and (tl-abn-node-p node 'Apply)
       (= (length (cdr node)) 2)
       (tl-abn-node-p (nth 2 node) 'Id)
       (not (tl-aldor--member-selection-p (nth 1 node)))))

(defun tl-aldor--qualified-target (abn head &optional arity)
  "Return the emitted operation name for a qualified HEAD, or nil.
ABN holds the resolved tables.  ARITY picks an overload when the
qualified domain defines the operation more than once.
HEAD is `(Qualify OP DOMAIN)' or `(Apply DOMAIN OP)'; the qualifier
names the instance whose operation OP is meant, either an imported one
or a domain the program defines."
  (let* ((selection (tl-aldor--member-selection-p head))
         (base (if selection (nth 2 head) (nth 1 head)))
         (qual (if selection (nth 1 head) (nth 2 head)))
         (op (and (tl-abn-node-p base 'Id) (tl-abn-id-name base)))
         (key (and op (tl-aldor--type-key abn qual)))
         (qname (if (consp key) (car key) key))
         (qargs (and (consp key) (cdr key)))
         (domain (and qname (gethash qname tl-aldor--domains))))
    (when op
      (cond
       (domain
        (let ((inst (if (tl-aldor-domain-params domain)
                        (or (cdr (assq qname tl-aldor--instance-env))
                            (cdr (assq qname tl-aldor--import-env))
                            (and qargs
                                 (tl-aldor--instance-for domain qargs)))
                      (tl-aldor--instance-for domain nil))))
          (and (tl-aldor-instance-p inst)
               (tl-aldor--instance-op inst op
                                      (tl-aldor--id-srcpos base)
                                      arity))))
       (t
        (let ((inst (or (cdr (assq qname tl-aldor--instance-env))
                        (cdr (assq qname tl-aldor--import-env)))))
          (and (tl-aldor-instance-p inst)
               (tl-aldor--instance-op inst op
                                      (tl-aldor--id-srcpos base)
                                      arity))))))))

(defun tl-aldor--effective-defaults (domain)
  "Return the default definitions visible to DOMAIN, nearest wins."
  (let ((table (make-hash-table :test #'eq)) out)
    (dolist (cat (reverse (tl-aldor--category-chain domain)))
      (let ((parent (gethash cat tl-aldor--domains)))
        (when parent
          (dolist (entry (tl-aldor-domain-defaults parent))
            (puthash (car entry) (cdr entry) table)))))
    (maphash (lambda (op def) (push (cons op def) out)) table)
    (sort out (lambda (a b)
                (string< (symbol-name (car a)) (symbol-name (car b)))))))

(defun tl-aldor--domain-op-defs (domain op)
  "Return DOMAIN's definitions of OP, overloads kept in source order.
An extension of OP replaces the body's own definitions, matching the
single-entry view `tl-aldor--domain-operations' presents.  A domain
that inherits OP's only definition from a category default reports
that default, so specialization and overloading see it."
  (let (ext own)
    (dolist (entry (tl-aldor-domain-extensions domain))
      (when (eq (car entry) op)
        (push (cdr entry) ext)))
    (if ext
        (nreverse ext)
      (dolist (entry (tl-aldor-domain-defs domain))
        (when (eq (car entry) op)
          (push (cdr entry) own)))
      (or (nreverse own)
          (let ((default (assq op (tl-aldor--effective-defaults domain))))
            (and default (list (cdr default))))))))

(defun tl-aldor--domain-lowering-defs (domain)
  "Return (OP . DEFINE) for every definition of DOMAIN to lower.
Unlike `tl-aldor--domain-operations' this keeps one entry per overload,
so a unary and a binary definition of the same operator both emit."
  (let ((seen (make-hash-table :test #'eq)) out)
    (dolist (entry (tl-aldor--domain-operations domain))
      (let* ((op (car entry))
             (defs (and op (tl-aldor--domain-op-defs domain op))))
        (unless (gethash op seen)
          (puthash op t seen)
          (if defs
              (dolist (def defs)
                (push (cons op def) out))
            (push entry out)))))
    (nreverse out)))

(defun tl-aldor--domain-operations (domain)
  "Return an ordered alist of OPERATION . DEFINE for DOMAIN.
Own definitions win over extensions, which win over defaults."
  (let ((order nil) (table (make-hash-table :test #'eq)))
    (dolist (entry (append (tl-aldor-domain-defs domain)
                           (tl-aldor-domain-extensions domain)))
      (let ((op (car entry)))
        (when op
          (unless (gethash op table)
            (push op order))
          (puthash op (cdr entry) table))))
    (dolist (entry (tl-aldor--effective-defaults domain))
      (unless (gethash (car entry) table)
        (push (car entry) order)
        (puthash (car entry) (cdr entry) table)))
    (mapcar (lambda (op) (cons op (gethash op table))) (nreverse order))))

(defun tl-aldor--domain-node-kind (_abn node)
  "Return `category', `domain', or nil for Define NODE."
  (let* ((name (and (eq (car-safe node) 'Define)
                    (tl-aldor--define-op-name node)))
         (domain (and name tl-aldor--domains
                      (gethash name tl-aldor--domains))))
    (cond ((null domain) nil)
          ((tl-aldor-domain-category-p domain) 'category)
          (t 'domain))))

(defun tl-aldor--domain-instances (domain)
  "Return the instances of DOMAIN requested by the program."
  (let ((seen (make-hash-table :test #'equal)) out)
    (dolist (req tl-aldor--instance-requests)
      (when (eq (car req) (tl-aldor-domain-name domain))
        (let ((inst (tl-aldor--instance-for domain (cdr req))))
          (unless (gethash (tl-aldor-instance-name inst) seen)
            (puthash (tl-aldor-instance-name inst) t seen)
            (push inst out)))))
    (nreverse out)))

(defun tl-aldor--lower-definition (abn def target)
  "Lower DEF with its emitted name overridden to TARGET.
ABN is the tree DEF came from."
  (let ((tl-aldor--name-override
         (list (cons (tl-aldor--define-srcpos def) target))))
    (tl-aldor--lower-define abn def)))

(defvar tl-aldor--domain-vars nil
  "Alist from a domain-local variable name to its Ref cell symbol.
A declaration with a value at a domain body level (`x: T := v') is
shared by every method, so the lowering gives it one top-level cell
and reads or writes it through that cell.")

(defun tl-aldor--domain-variable-assigns (node)
  "Return the Assign nodes that declare shared variables in domain NODE.
NODE is a domain Define; the body-level `x: T := v' forms become cells
instead of per-call locals."
  (let* ((value (nth 2 node))
         (body (tl-aldor--type-body value))
         out)
    (dolist (el (tl-aldor--type-elements body))
      (let* ((item (if (tl-abn-node-p el 'Local) (nth 1 el) el))
             (inner (if (tl-abn-node-p item 'Free) (nth 1 item) item))
             (lhs (and (tl-abn-node-p inner 'Assign) (nth 1 inner))))
        (when (or (tl-abn-node-p lhs 'Id)
                  (and (tl-abn-node-p lhs 'Declare)
                       (tl-abn-node-p (nth 1 lhs) 'Id)))
          (push inner out))))
    (nreverse out)))

(defun tl-aldor--domain-free-vars (node)
  "Return (NAME . INIT) for every `free' declaration in domain NODE.
NODE is a domain Define.  A free variable is shared by every method,
wherever its declaration appears, so it becomes one cell per instance.
INIT is the initializer node, or nil for a bare declaration."
  (let (out)
    (cl-labels
        ((add (id init)
           (when (tl-abn-node-p id 'Id)
             (let ((name (tl-abn-id-name id)))
               (when (and name (not (assq name out)))
                 (push (cons name init) out)))))
         (walk (n)
           (when (consp n)
             (cond
              ((eq (car n) 'Declare) nil)
              ((eq (car n) 'Id) nil)
              ((eq (car n) 'Free)
               (let ((inner (nth 1 n)))
                 (cond
                  ((tl-abn-node-p inner 'Comma)
                   (dolist (id (cdr inner)) (add id nil)))
                  ((tl-abn-node-p inner 'Declare)
                   (add (nth 1 inner) nil))
                  ((tl-abn-node-p inner 'Id)
                   (add inner nil))
                  ((tl-abn-node-p inner 'Assign)
                   (let ((lhs (nth 1 inner))
                         (rhs (nth 2 inner)))
                     (cond
                      ((tl-abn-node-p lhs 'Declare)
                       (add (nth 1 lhs) rhs))
                      ((tl-abn-node-p lhs 'Id)
                       (add lhs rhs)))))
                  (t (walk inner)))))
              (t (walk (car n))
                 (when (consp (cdr n)) (walk (cdr n))))))))
      (walk (nth 2 node)))
    (nreverse out)))

(defun tl-aldor--domain-variable-cell (name inst)
  "Return the cell symbol holding domain variable NAME of INST."
  (intern (format "%s$%s" name (tl-aldor-instance-name inst))))

(defun tl-aldor--lower-domain-variable (abn var inst)
  "Return the init form for domain variable VAR of INST.
ABN is the tree the initializer came from; VAR is (NAME . INIT)."
  (let* ((name (car var))
         (cell (tl-aldor--domain-variable-cell name inst))
         (value (if (cdr var)
                    (tl-aldor--lower-expr abn (cdr var) nil)
                  'nil)))
    (list `(define ,cell (NewRef ,value)))))

(defun tl-aldor--lower-domain-instance (abn domain inst &optional vars)
  "Lower every operation of DOMAIN for INST.
ABN is the tree the domain came from.  VARS are (NAME . INIT) pairs
for the variables shared by the methods, each emitted as a cell after
the operations."
  (let* ((tl-aldor--instance-env (tl-aldor--instance-env-for domain inst))
         (body-imports (cl-mapcan
                        (lambda (import) (tl-aldor--import-bindings abn import))
                        (tl-aldor-domain-imports domain)))
         (tl-aldor--import-env (append tl-aldor--instance-env
                                       body-imports
                                       tl-aldor--import-env))
         (tl-aldor--domain-vars
          (mapcar (lambda (var)
                    (cons (car var)
                          (tl-aldor--domain-variable-cell (car var) inst)))
                  vars))
         forms)
    (dolist (entry (tl-aldor--domain-lowering-defs domain))
      (let* ((op (car entry))
             (def (cdr entry))
             (target (tl-aldor--instance-def-name inst op def)))
        (setq forms (append (tl-aldor--lower-definition abn def target)
                            forms))))
    (dolist (var vars)
      (setq forms (append (tl-aldor--lower-domain-variable abn var inst)
                          forms)))
    (nreverse forms)))

(defun tl-aldor--lower-domain (abn node)
  "Lower the domain Define NODE into one form list per instance.
ABN is the tree NODE came from."
  (let* ((domain (gethash (tl-aldor--define-op-name node)
                          tl-aldor--domains))
         (instances (if (tl-aldor-domain-params domain)
                        (tl-aldor--domain-instances domain)
                      (list (tl-aldor--instance-for domain nil))))
         (assigns (tl-aldor--domain-variable-assigns node))
         (vars (tl-aldor--domain-free-vars node))
         forms)
    (dolist (assign assigns)
      (let* ((lhs (nth 1 assign))
             (id (if (tl-abn-node-p lhs 'Declare) (nth 1 lhs) lhs))
             (name (tl-abn-id-name id))
             (cell (and name (assq name vars))))
        (cond
         (cell (setcdr cell (nth 2 assign)))
         (name (setq vars (append vars
                                  (list (cons name (nth 2 assign)))))))))
    (dolist (inst instances)
      (setq forms (append (tl-aldor--lower-domain-instance
                           abn domain inst vars)
                          forms)))
    (nreverse forms)))

(defun tl-aldor--lower-extend (abn node)
  "Lower an external `Extend' NODE; known domains are handled elsewhere.
A target that only the extension introduces is lowered as one
instance: its operation calls need the same `op$domain' names a
`Define' body would get.  ABN is the tree NODE came from."
  (let* ((def (nth 1 node))
         (target (and (tl-abn-node-p def 'Define)
                      (tl-aldor--define-op-name def)))
         (domain (and target (gethash target tl-aldor--domains))))
    (cond
     ((and domain (gethash target tl-aldor--extension-targets))
      (tl-aldor--lower-domain-instance
       abn domain (tl-aldor--instance-for domain nil)))
     ((null domain)
      (let (forms)
        (dolist (inner (tl-aldor--add-defines
                        (tl-aldor--type-body (nth 2 def)) abn))
          (setq forms (append (tl-aldor--lower-define abn inner) forms)))
        (nreverse forms))))))

(defvar tl-aldor--exception-var nil
  "While lowering an except clause, (ID-NAME . IR-VARIABLE).
The variable holds the raised exception record.  `Has' tests on
ID-NAME become runtime category checks on that record, and a
`throw' of ID-NAME re-raises the original exception unchanged.")

(defun tl-aldor--lower-has (abn node)
  "Return True or False for a `Has' NODE decided from the domain table.
ABN holds the resolved tables.  Inside an except clause, a test on
the bound exception identifier is emitted as a runtime check of the
raised record instead of being decided statically."
  (let* ((left (nth 1 node))
         (right (nth 2 node))
         (lkey (tl-aldor--type-key abn left))
         (rkey (tl-aldor--type-key abn right))
         (lname (if (consp lkey) (car lkey) lkey))
         (rname (or (if (consp rkey) (car rkey) rkey)
                    (tl-aldor--raise-domain-name right)))
         (domain (and lname (gethash lname tl-aldor--domains)))
         (inst (and lname (cdr (assq lname tl-aldor--instance-env)))))
    (cond
     ((and tl-aldor--exception-var
           (tl-abn-node-p left 'Id)
           (eq (tl-abn-id-name left) (car tl-aldor--exception-var)))
      (let ((target (or rname (tl-aldor--raise-domain-name right))))
        (if target
            (let ((var (cdr tl-aldor--exception-var)))
              `(or (eq (Field ,var 1) (quote ,target))
                   (memq (quote ,target) (Field ,var 2))))
          'False)))
     ((or (null rname) (eq lname rname)) 'True)
     (domain
      (if (memq rname (tl-aldor--category-chain domain)) 'True 'False))
     ((tl-aldor-instance-p inst)
      (let ((owner (gethash (tl-aldor-instance-domain inst)
                            tl-aldor--domains)))
        (if (and owner (memq rname (tl-aldor--category-chain owner)))
            'True
          'False)))
     (t 'True))))

(defun tl-aldor-program-path ()
  "Return the Aldor compiler executable path."
  (or tl-aldor-program
      (executable-find "aldor")
      (let ((fallback (expand-file-name "~/.local/bin/aldor")))
        (and (file-executable-p fallback) fallback))
      (signal 'termlisp-aldor-error '("aldor executable not found"))))

(defun tl-aldor-fricas-algebra-dir ()
  "Return the FriCAS algebra directory used for -Y and -I."
  (expand-file-name "algebra" tl-aldor-fricas-dir))

(defun tl-aldor-available-p ()
  "Return non-nil if the Aldor toolchain looks usable."
  (and (ignore-errors (tl-aldor-program-path) t)
       (file-directory-p (tl-aldor-fricas-algebra-dir))))

(defvar tl-aldor--last-fallback-reason nil
  "Why the most recent built-in compilation fell back to `-Fabn'.
Nil means the built-in path succeeded (or was not used).")

(defun tl-aldor--builtin-global-names (tree)
  "Return a hash table of the names TREE defines at top level."
  (let ((names (make-hash-table :test #'eq)))
    (cl-labels ((walk (node)
                  (cond
                   ((not (consp node)) nil)
                   ((eq (car node) 'Define)
                    (let ((decl (nth 1 node)))
                      (when (tl-abn-node-p decl 'Declare)
                        (let ((id (nth 1 decl)))
                          (when (tl-abn-node-p id 'Id)
                            (puthash (tl-abn-id-name id) t names)))))
                    (walk (nth 2 node)))
                   ((eq (car node) 'Id) nil)
                   ((not (listp (cdr node))) nil)
                   (t (mapc #'walk (cdr node))))))
      (walk tree))
    names))

(defun tl-aldor--builtin-application-name (node)
  "Return the head name of application NODE, or nil.
A curried application is followed through its left spine."
  (let ((head (and (tl-abn-node-p node 'Apply) (nth 1 node))))
    (while (tl-abn-node-p head 'Apply)
      (setq head (nth 1 head)))
    (and (tl-abn-node-p head 'Id) (tl-abn-id-name head))))

(defun tl-aldor--builtin-type-dependency (tree)
  "Return (NAME . POSITION) for a node in TREE that needs a syme type.
The built-in parser carries written declarations only, so an
application of a variable that the file does not define (a record
field, array index or higher-order parameter) cannot be classified
without guessing.  Those are refused by name and position instead."
  (let ((globals (tl-aldor--builtin-global-names tree))
        (found nil))
    (cl-labels ((walk (node)
                  (when (and (consp node) (not found))
                    (cond
                     ((eq (car node) 'Id) nil)
                     ((not (listp (cdr node))) nil)
                     ;; Declarations and types are not expressions; a
                     ;; type constructor such as `->' is not an
                     ;; application the lowerer must classify.
                     ((eq (car node) 'Declare) (walk (nth 1 node)))
                     ;; A type alias's value is a type expression.
                     ((and (eq (car node) 'Define)
                           (tl-abn-node-p (nth 1 node) 'Id))
                      nil)
                     ;; A `With' base is a type, not an expression; its
                     ;; `within' half holds the declarations to check.
                     ((eq (car node) 'With) (walk (nth 2 node)))
                     ((memq (car node)
                            '(Import Inline ForeignImport ForeignExport
                              Builtin))
                      (walk (nth 1 node)))
                     ;; Both operands of `has' are types or categories,
                     ;; not expressions the lowerer must classify.
                     ((eq (car node) 'Has) nil)
                     ((eq (car node) 'Export)
                      (walk (nth 1 node))
                      (walk (nth 2 node))
                      (walk (nth 3 node)))
                     ((eq (car node) 'Add) (walk (nth 2 node)))
                     ;; A coercion's second operand is a type.
                     ((memq (car node)
                            '(PretendTo RestrictTo CoerceTo Qualify))
                      (walk (nth 1 node)))
                     ;; A lambda is `(params result-type body label)';
                     ;; the result type is not an expression.
                     ((eq (car node) 'Lambda)
                      (walk (nth 1 node))
                      (walk (nth 3 node))
                      (walk (nth 4 node)))
                     ((tl-abn-node-p node 'Apply)
                      (let* ((name (tl-aldor--builtin-application-name node))
                             (id (let ((head (nth 1 node)))
                                   (while (tl-abn-node-p head 'Apply)
                                     (setq head (nth 1 head)))
                                   head)))
                        (when (and name
                                   (not (gethash name globals))
                                   (not (assoc (symbol-name name)
                                               tl-aldor--ops))
                                   (not (memq name
                                              '(bracket union case and or not)))
                                   ;; A name an installed summary lists as
                                   ;; a domain or category is a type
                                   ;; constructor used as a value, not a
                                   ;; call target.
                                   (not (gethash name (tl-aldor-asy-index)))
                                   (not (and (tl-abn-node-p id 'Id)
                                             (cdr (assq 'type
                                                        (tl-abn-id-syme id)))))
                                   ;; A lexically bound name the scope
                                   ;; pass resolved, even without a
                                   ;; written type, is a variable or a
                                   ;; destructured field the lowerer
                                   ;; applies as a function value.
                                   (not (and (tl-abn-node-p id 'Id)
                                             (assq 'bound
                                                   (tl-abn-id-syme id)))))
                          (setq found (cons name
                                            (and (tl-abn-node-p id 'Id)
                                                 (tl-aldor--node-position
                                                  id))))))
                      (mapc #'walk (cdr node)))
                     (t (mapc #'walk (cdr node)))))))
      (walk tree))
    (or found
        ;; A bare unresolved name has no application to flag, but the
        ;; scope pass recorded it with its source position.  Never let
        ;; lowering silently intern it as a fresh binding.
        (let ((unresolved (tl-aldor-scope-unresolved)))
          (and unresolved
               (cons (car (car unresolved))
                     (cadr (car unresolved))))))))

(defun tl-aldor--lower-builtin-file (as-file library)
  "Lower AS-FILE through the built-in parser for LIBRARY.
The parser supplies written declarations and macro expansion; the
scope pass adds the expression types the lowering reads.  Applications
that still have no recoverable type are refused by name and position;
`:fallback' retries the reference compiler when that happens."
  (let* ((fricas (equal library "fricas"))
         (include-dirs (and fricas
                            (list (tl-aldor-fricas-algebra-dir))))
         (tree (tl-aldor-scope-annotate
                (tl-aldor-macro-expand
                 (tl-aldor-parse-file as-file include-dirs))))
         (dependency (tl-aldor--builtin-type-dependency tree)))
    (when dependency
      (let ((pos (cdr dependency)))
        (signal 'termlisp-aldor-error
                (list (format "Application of |%s|%s needs an inferred syme type; use `:parser reference' or `:fallback'"
                              (car dependency)
                              (if pos
                                  (format " at %s"
                                          (tl-source-position-string pos))
                                ""))))))
    (tl-aldor-source (tl-aldor-lower
                      (tl-abn--make :tree tree))
                     (tl-aldor-scope-external-names))))

(defun tl-aldor--compile-reference (as-file library output byte-compile)
  "Compile AS-FILE with `aldor -Fabn' and return the Lisp source.
LIBRARY is passed to the linker; OUTPUT and BYTE-COMPILE mirror the
options of `tl-aldor-compile-file'."
  (let ((abn-file (make-temp-file "termlisp-aldor-" nil ".abn")))
    (unwind-protect
        (progn
          (tl-aldor--run-compiler as-file abn-file library)
          (let ((source (tl-aldor-source
                         (tl-aldor-lower-abn-file abn-file))))
            (when output
              (with-temp-file output
                (insert source))
              (when byte-compile
                (byte-compile-file output)))
            source))
      (when (file-exists-p abn-file)
        (delete-file abn-file)))))

;;;###autoload
(defun tl-aldor-compile-file (as-file &rest opts)
  "Compile Aldor AS-FILE to Emacs Lisp.
Options plist:
  :output FILE       write the generated source to FILE
  :byte-compile     also byte-compile the output (requires :output)
  :library NAME     Aldor library to link (default \"fricas\")
  :parser SYMBOL    `reference' (default) for `aldor -Fabn', or
                    `builtin' for prep, lex, layout, parse and lower
  :fallback BOOL    when non-nil (the default for `builtin'), retry the
                    reference compiler after a built-in failure and
                    record the cause in `tl-aldor--last-fallback-reason'
Return the generated Emacs Lisp source string."
  (let ((output (plist-get opts :output))
        (byte-compile (plist-get opts :byte-compile))
        (library (or (plist-get opts :library) "fricas"))
        (parser (or (plist-get opts :parser) 'reference))
        (fallback (plist-get opts :fallback)))
    (unless (memq parser '(reference builtin))
      (signal 'termlisp-aldor-error
              (list (format "Unknown :parser %S (use `reference' or `builtin')"
                            parser))))
    (when (and byte-compile (not output))
      (signal 'termlisp-aldor-error
              '(":byte-compile requires :output")))
    (if (eq parser 'reference)
        (progn
          (setq tl-aldor--last-fallback-reason nil)
          (tl-aldor--compile-reference as-file library output byte-compile))
      (let ((fallback (if (plist-member opts :fallback) fallback t)))
        (condition-case err
            (progn
              (setq tl-aldor--last-fallback-reason nil)
              (let ((source (tl-aldor--lower-builtin-file as-file library)))
                (when output
                  (with-temp-file output
                    (insert source))
                  (when byte-compile
                    (byte-compile-file output)))
                source))
          (error
           (let ((reason (error-message-string err)))
             (if (not fallback)
                 (signal (car err) (cdr err))
               (setq tl-aldor--last-fallback-reason reason)
               (when tl-aldor-verbose
                 (message "Built-in parser failed: %s; falling back to -Fabn"
                          reason))
               (tl-aldor--compile-reference
                as-file library output byte-compile)))))))))

(defun tl-aldor--run-compiler (as-file abn-file &optional library)
  "Run the Aldor compiler on AS-FILE, producing ABN-FILE.
LIBRARY defaults to \"fricas\"; other libraries (such as \"axllib\")
are linked without the FriCAS algebra search path."
  (let* ((library (or library "fricas"))
         (fricas (equal library "fricas"))
         (algebra (and fricas (tl-aldor-fricas-algebra-dir)))
         (as-file (expand-file-name as-file)))
    (when (and fricas (not (file-directory-p algebra)))
      (signal 'termlisp-aldor-error
              (list (format "FriCAS algebra directory missing: %s" algebra))))
    (unless (file-exists-p as-file)
      (signal 'termlisp-aldor-error
              (list (format "No such file: %s" as-file))))
    (let ((default-directory (file-name-directory (expand-file-name abn-file))))
      (with-temp-buffer
        (let ((status (apply #'call-process (tl-aldor-program-path) nil t nil
                             "-O"
                             (format "-Fabn=%s" abn-file)
                             (format "-l%s" library)
                             (append (and fricas (list "-Y" algebra
                                                       "-I" algebra))
                                     (list as-file)))))
          (when tl-aldor-verbose
            (message "%s" (buffer-string)))
          (unless (eq status 0)
            (signal 'termlisp-aldor-error
                    (list (format "aldor exited with %d:\n%s"
                                  status (buffer-string)))))
          (unless (file-exists-p abn-file)
            (signal 'termlisp-aldor-error
                    (list "aldor produced no .abn output"))))))))

(defun tl-aldor-lower-abn-file (file)
  "Read ABN FILE and lower it to a list of termlisp forms."
  (tl-aldor-lower (tl-abn-read-file file)))

(defun tl-aldor-lower (abn)
  "Lower ABN, a `tl-abn' struct, into a list of termlisp forms."
  (let ((tl-aldor--user-functions nil)
        (tl-aldor--define-mangle nil)
        (tl-aldor--tuple-fns nil)
        (tl-aldor--local-fn-results nil)
        (tl-aldor--reserved-def-params (make-hash-table :test #'eq))
        (tl-aldor--domains (make-hash-table :test #'eq))
        (tl-aldor--extension-targets (make-hash-table :test #'eq))
        (tl-aldor--def-owner (make-hash-table :test #'equal))
        (tl-aldor--instances (make-hash-table :test #'equal))
        (tl-aldor--instance-requests nil)
        (tl-aldor--instance-env nil)
        (tl-aldor--import-env nil)
        (tl-aldor--name-override nil)
        (tl-aldor--current-abn abn)
        (tl-aldor--positions (make-hash-table :test #'eq)))
    (tl-aldor--scan-defines abn (tl-abn-tree abn))
    (tl-aldor--scan-domains abn (tl-abn-tree abn))
    (tl-aldor--collect-instance-requests abn (tl-abn-tree abn))
    (let ((forms (nreverse (tl-aldor--lower-top abn (tl-abn-tree abn) nil))))
      (setq tl-aldor--last-positions tl-aldor--positions)
      forms)))

(declare-function tl-emit-program "termlisp-emit" (forms &optional positions))

(defun tl-aldor-source (forms &optional externals)
  "Render termlisp FORMS as Emacs Lisp source.
EXTERNALS, when non-nil, is a hash table or list of names supplied by
an imported archive; the IR verifier accepts them as call targets with
unknown arity."
  (let ((tl-verify-externals
         (cond
          ((hash-table-p externals) externals)
          (externals
           (let ((table (make-hash-table :test #'eq)))
             (dolist (name externals) (puthash name t table))
             table))
          (t nil))))
    (tl-verify-program forms tl-aldor--last-positions))
  (let* ((positions tl-aldor--last-positions)
         (emitted (tl-emit-program forms positions)))
    (concat ";;; -*- lexical-binding: t -*-\n"
            "(require 'cl-lib)\n"
            (mapconcat
             (lambda (form)
               (let* ((name (pcase form
                              (`(defun ,n . ,_) n)
                              (`(defconst ,n . ,_) n)
                              (_ nil)))
                      (pos (and name positions
                                (if (hash-table-p positions)
                                    (gethash name positions)
                                  (cdr (assoc name positions))))))
                 (concat (if pos
                             (format ";;; %s:%s:%s\n"
                                     (nth 0 pos) (nth 1 pos) (nth 2 pos))
                           "")
                         (pp-to-string form))))
             emitted
             ""))))

(defun tl-aldor--where-body (node)
  "Return NODE's expression child, descending a `where' onto a definition."
  (let ((value (nth 2 node)))
    (while (and (tl-abn-node-p value 'Lambda)
                (tl-abn-node-p (nth 3 value) 'Lambda))
      (setq value (nth 3 value)))
    (if (tl-abn-node-p value 'Lambda)
        (nth 3 value)
      value)))

(defun tl-aldor--wrap-lambda-body (value body)
  "Return VALUE, a Lambda or curried Lambda chain, with innermost BODY."
  (if (and (tl-abn-node-p value 'Lambda)
           (tl-abn-node-p (car (last (cdr value))) 'Lambda))
      (cons 'Lambda
            (cons (nth 1 value)
                  (cons (nth 2 value)
                        (list (tl-aldor--wrap-lambda-body
                               (nth 3 value) body)))))
    (if (tl-abn-node-p value 'Lambda)
        (list 'Lambda (nth 1 value) (nth 2 value) body)
      body)))

(defun tl-aldor--where-definition (node)
  "Return NODE's final Define with its body under the where locals.
NODE is `(Where LOCALS... DEFINE)'.  Returns nil when the last child is
not a Define, in which case the whole Where is an expression."
  (let* ((kids (cdr node))
         (def (car (last kids)))
         (locals (butlast kids)))
    (when (and (tl-abn-node-p def 'Define) locals)
      (let* ((value (nth 2 def))
             (body (tl-aldor--where-body def))
             (where (if (= (length locals) 1)
                        (list 'Where (car locals) body)
                      (cons 'Where
                            (cons (apply #'tl-abn-node 'Sequence locals)
                                  (list body))))))
        (list 'Define (nth 1 def)
              (tl-aldor--wrap-lambda-body value where))))))

(defun tl-aldor--lower-top (abn node acc)
  "Lower top-level NODE onto ACC, returning the new accumulator.
Top-level statements are lowered left to right with a substitution
frame threaded across siblings, so `pok := ...' before a later use
substitutes.  Declarative nodes (imports, category/domain bodies) are
skipped or descended into for their inner defines; everything else
lowers as an expression statement."
  (cond ((not (consp node)) acc)
        ((eq (car node) 'Where)
         (let ((definition (tl-aldor--where-definition node)))
           (if definition
               (tl-aldor--lower-top abn definition acc)
             (append (list (tl-aldor--lower-expr abn node nil))
                     acc))))
        ((eq (car node) 'Define)
         (pcase (tl-aldor--domain-node-kind abn node)
           ('domain (append (tl-aldor--lower-domain abn node) acc))
           ('category acc)
           (_ (append (tl-aldor--lower-define abn node) acc))))
        ((eq (car node) 'Extend)
         (append (tl-aldor--lower-extend abn node) acc))
        ((eq (car node) 'Import)
         (setq tl-aldor--import-env
               (append (tl-aldor--import-bindings abn node)
                       tl-aldor--import-env))
         acc)
        ((memq (car node)
               '(Inline Declare Export Local Nothing
                 ForeignImport ForeignExport))
         acc)
        ((eq (car node) 'Sequence)
         (let ((frame nil)
               (kids (cdr node)))
           (while kids
             (let ((child (car kids)))
               (setq kids (cdr kids))
               (pcase (car-safe child)
                 ;; Flatten nested statement sequences and the bodies
                 ;; of extend/with blocks into this statement list.
                 ('Sequence
                  (setq kids (append (cdr child) kids)))
                 ((or 'Add 'With)
                  (let ((body (nth 2 child)))
                    (when (tl-abn-node-p body 'Sequence)
                      (setq kids (append (cdr body) kids)))))
                 ('Extend
                  (setq acc (append (tl-aldor--lower-extend abn child)
                                    acc)))
                 ('Where
                  (setq acc (tl-aldor--lower-top abn child acc)))
                 ('Import
                  (setq tl-aldor--import-env
                        (append (tl-aldor--import-bindings abn child)
                                tl-aldor--import-env)))
                  ('Define
                   (pcase (tl-aldor--domain-node-kind abn child)
                     ('domain
                      (setq acc (append (tl-aldor--lower-domain abn child)
                                        acc)))
                     ('category nil)
                     (_
                      (setq acc (append (tl-aldor--lower-define abn child)
                                        acc)))))
                  ('Local
                   (let ((inner (nth 1 child)))
                     (cond
                      ;; `local cons ... == ...' wraps its define.
                      ((tl-abn-node-p inner 'Define)
                       (setq acc (tl-aldor--lower-top abn inner acc)))
                      ((tl-abn-node-p inner 'Sequence)
                       (dolist (sub (cdr inner))
                         (when (tl-abn-node-p sub 'Define)
                           (setq acc (tl-aldor--lower-top
                                      abn sub acc)))))
                      ((and (tl-abn-node-p inner 'Assign)
                            (tl-abn-node-p (nth 1 inner) 'Declare))
                       (let* ((decl (nth 1 inner))
                              (name (tl-abn-id-name (nth 1 decl)))
                              (rhs-node (nth 2 inner))
                              (rhs (if (tl-aldor--type-expr-p rhs-node)
                                       (tl-aldor--type-value)
                                     (tl-aldor--lower-expr
                                      abn rhs-node frame))))
                         (when name
                           (push (cons name rhs) frame)))))))
                ('Assign
                 (let ((res (tl-aldor--lower-top-assign abn child frame)))
                   (setq frame (car res))
                   (dolist (form (cdr res))
                     (push form acc))))
                  ((or 'nil 'Nothing 'Import 'Inline 'Declare 'Export
                       'ForeignImport 'ForeignExport 'Default)
                   nil)
                 (_
                  (push (tl-aldor--lower-expr abn child frame) acc)))))
           acc))
        (t
         (cons (tl-aldor--lower-expr abn node nil) acc))))

(defun tl-aldor--lower-top-assign (abn node frame)
  "Lower top-level assignment NODE in FRAME.
Returns a cons (NEW-FRAME . FORMS).  A simple assignment to a
substitutable value needs no emitted form: a later statement reads
the bound value by substitution, and NEW-FRAME shadows FRAME.  A
tuple assignment evaluates its right-hand side once, setqs a
temporary, and setqs each target from the tuple vector; NEW-FRAME
maps every target to itself so later statements read those
variables."
  (let* ((lhs (nth 1 node))
         (rhs-node (nth 2 node))
         (rhs (if (tl-aldor--type-expr-p rhs-node)
                  (tl-aldor--type-value)
                (tl-aldor--lower-expr abn rhs-node frame))))
    (cond
     ((tl-abn-node-p lhs 'Declare)
      (let ((name (tl-aldor--decl-name lhs)))
        (cons (cons (cons name
                          (tl-aldor--wrap-array-literal
                           abn lhs rhs-node rhs))
                    frame)
              nil)))
     ((tl-abn-node-p lhs 'Id)
      (let ((name (tl-abn-id-name lhs)))
        (if name
            (cons (cons (cons name rhs) frame) nil)
          (cons frame nil))))
     ((tl-abn-node-p lhs 'Comma)
      (let ((names (mapcar #'tl-abn-id-name (cdr lhs))))
        (if (or (memq nil names) (not rhs))
            (cons frame nil)
          (let ((tv (intern "%%tt")))
            (cons (append (mapcar (lambda (n) (cons n n)) names) frame)
                  (list
                   `(Seq (Setq ,tv ,rhs)
                         ,@(cl-loop for n in names
                                    for i from 0
                                    collect
                                    `(Setq ,n (ArrayRef ,tv ,i))))))))))
     (t (cons frame nil)))))

(defun tl-aldor--lower-define (abn node)
  "Lower a |Define| NODE into an accumulator-style list of forms.
Macro defines (an Id declaration) emit nothing.  Domain and category
definitions (`add'/`with' values, optionally label-wrapped) emit no
form of their own: the body is lowered as a top-level block so its
operation defines are collected.  Ordinary functions and constants
yield a single form."
  (let ((decl (nth 1 node))
        (value (nth 2 node)))
    (cond
     ;; `Rep ==> Integer'-style macro: compile-time only.
     ((tl-abn-node-p decl 'Id)
      nil)
     ((not (tl-abn-node-p decl 'Declare))
      (signal 'termlisp-aldor-error
              (list (format "define without declaration: %S" (car decl)))))
     (t
      (let ((name (tl-aldor--decl-name decl)))
        (cond
         ((tl-aldor--type-node-p value)
          (let ((body (tl-aldor--type-body value)))
            (when body
              (tl-aldor--lower-top abn body nil))))
         ((tl-abn-node-p value 'Lambda)
          (let* ((body (car (last (cdr value))))
                 ;; A curried type constructor `C(I)(n) == add {...}'
                 ;; nests lambdas around the real body; the innermost
                 ;; body decides whether this define is type-level.
                 (tail body))
            (while (tl-abn-node-p tail 'Lambda)
              (setq tail (car (last (cdr tail)))))
            (if (tl-aldor--type-node-p tail)
                (let ((inner (tl-aldor--type-body tail)))
                  (when inner
                    (tl-aldor--lower-top abn inner nil)))
              (let* ((names (tl-aldor--param-names (nth 1 value)))
                     (pre (cl-remove-if
                           (lambda (n)
                             (or (memq n names)
                                 (assq n tl-aldor--domain-vars)))
                           (delete-dups
                            (tl-aldor--expr-assign-names body))))
                     (env (append (mapcar (lambda (n) (cons n n)) names)
                                  (mapcar (lambda (n) (cons n n)) pre)
                                  (mapcar (lambda (v)
                                            (cons (car v)
                                                  (list 'Field (cdr v) 0)))
                                          tl-aldor--domain-vars)))
                     (tests (tl-aldor--param-guard-tests abn (nth 1 value))))
                (push name tl-aldor--user-functions)
                 (let* ((inner (tl-aldor--wrap-return
                               body
                               (tl-aldor--lower-expr abn body env)))
                        (inner (tl-aldor--prebind-let pre inner))
                        (inner (if tests
                                   `(%guard (and ,@tests) ,inner)
                                 inner)))
                   (list `(define (,name ,@names) ,inner)))))))
         (t
          (push name tl-aldor--user-functions)
          (list `(define ,name
                   ,(tl-aldor--wrap-return
                     value
                     (tl-aldor--lower-expr abn value nil)))))))))))

(defun tl-aldor--lower-expr-assign (abn expr env)
  "Lower expression-position assignment EXPR given ENV.
An assignment to a variable writes it and yields the written value.
A field or element write (`r.f := v', `a(i) := v') updates the
receiver variable and yields the value as well.  The receiver must
already be a real variable: an expression cannot rebind a substitution
local for the rest of a sequence."
  (let ((lhs (nth 1 expr))
        (rhs (tl-aldor--lower-expr abn (nth 2 expr) env)))
    (cond
     ((tl-abn-node-p lhs 'Id)
      (let* ((name (tl-abn-id-name lhs))
             (hit (and name (assq name env)))
             (cell (and name (cdr (assq name tl-aldor--domain-vars)))))
        (cond
         (cell
          `(Let ((tl-assign-tmp ,rhs))
                (Seq (FieldSet ,cell 0 tl-assign-tmp) tl-assign-tmp)))
         ((not (and hit (eq (cdr hit) name)))
          (signal 'termlisp-aldor-error
                  (list (format "Expression assignment to non-variable |%s|"
                                name))))
         (t
          `(Let ((tl-assign-tmp ,rhs))
                (Seq (Setq ,name tl-assign-tmp) tl-assign-tmp))))))
     ((tl-abn-node-p lhs 'Apply)
      (let* ((kids (cdr lhs))
             (recv (car kids)))
        (unless (= (length kids) 2)
          (signal 'termlisp-aldor-error
                  '("Unsupported assignment target")))
        (let* ((rname (or (and (tl-abn-node-p recv 'Id)
                               (tl-abn-id-name recv))
                          (tl-aldor--recv-var-name recv)))
               (ty (tl-aldor--resolve-type-alias
                    abn (tl-aldor--expr-type-sefo abn recv)))
               (ty-name (tl-aldor--self-domain-name
                         (and ty (tl-aldor--sefo-head-name abn ty))))
               (hit (and rname (assq rname env)))
               (field-p (memq ty-name '(Record Union)))
               (array-p (memq ty-name
                              '(PrimitiveArray PackedPrimitiveArray ArrayType Array Vector String)))
               (set-op (and (not field-p) (not array-p)
                            (tl-aldor--element-op-target
                             abn recv 'set! 3))))
          (unless (or (and rname hit (or field-p array-p))
                      set-op)
            (signal 'termlisp-aldor-error
                    (list (format
                           "Expression assignment to non-variable |%s|"
                           rname))))
          (let* ((identity (and hit (eq (cdr hit) rname)))
                 (write (and (not field-p)
                             (cond
                         (set-op
                          `(,set-op
                            ,(if identity
                                 rname
                               (tl-aldor--lower-expr abn recv env))
                            ,(tl-aldor--lower-expr abn (cadr kids) env)
                            tl-assign-tmp))
                         (t
                          `(ArraySet
                            ,(if identity
                                 rname
                               (tl-aldor--lower-expr abn recv env))
                            ,(tl-aldor--array-index-ir
                              ty-name
                              (tl-aldor--lower-expr abn (cadr kids) env))
                            tl-assign-tmp))))))
            (if field-p
                (let* ((tag (cadr kids))
                       (tag-name (and (tl-abn-node-p tag 'Id)
                                      (tl-abn-id-name tag)))
                       (idx (and tag-name
                                 (tl-aldor--decl-index
                                  abn (tl-aldor--sefo-declares ty)
                                  tag-name))))
                  (unless idx
                    (signal 'termlisp-aldor-error
                            '("Unsupported assignment target")))
                  (let ((slot (if (eq ty-name 'Union) 1 idx)))
                    (if identity
                        `(Let ((tl-assign-tmp ,rhs))
                           (Seq (Setq ,rname
                                      (FieldSet ,rname ,slot
                                                tl-assign-tmp))
                                tl-assign-tmp))
                      ;; A substitution local cannot be rebound for the
                      ;; rest of the sequence, but its field write still
                      ;; has to be evaluated; an object with mutable
                      ;; representation observes it in place.
                      `(Let ((tl-assign-tmp ,rhs))
                         (Seq (FieldSet ,(tl-aldor--lower-expr
                                          abn recv env)
                                        ,slot tl-assign-tmp)
                              tl-assign-tmp)))))
              `(Let ((tl-assign-tmp ,rhs))
                 (Seq ,write tl-assign-tmp)))))))
     ((tl-abn-node-p lhs 'Comma)
      (let* ((targets (cdr lhs))
             (rhs-node (nth 2 expr))
             (names (mapcar (lambda (node)
                              (and (tl-abn-node-p node 'Id)
                                   (tl-abn-id-name node)))
                            targets))
             (tuple-p (tl-abn-node-p rhs-node 'Comma))
             (values (and tuple-p (cdr rhs-node))))
        (unless (and names (cl-every #'identity names))
          (signal 'termlisp-aldor-error
                  '("Unsupported assignment target")))
        (dolist (name names)
          (let ((hit (and name (assq name env))))
            (unless (and hit (eq (cdr hit) name))
              (signal 'termlisp-aldor-error
                      (list (format
                             "Expression assignment to non-variable |%s|"
                             name))))))
        (when (and tuple-p (/= (length values) (length names)))
          (signal 'termlisp-aldor-error
                  '("Unsupported assignment target")))
        (let ((temps (cl-loop for i from 0 below (length names)
                              collect (intern (format "%%ta%d" i))))
              (tv (intern "%%tt")))
          ;; Evaluate every right-hand value before writing any target,
          ;; so `(a, b) := (b, a)' swaps.  A single expression yields a
          ;; tuple vector that is destructured by index.
          `(Let ,(if tuple-p
                     (cl-mapcar (lambda (temp node)
                                  (list temp (tl-aldor--lower-expr
                                              abn node env)))
                                temps values)
                   (cons (list tv rhs)
                         (cl-loop for temp in temps
                                  for i from 0
                                  collect (list temp
                                                (list 'ArrayRef tv i)))))
                ,@(cl-mapcar (lambda (name temp)
                               (list 'Setq name temp))
                             names temps)
                (Record ,@temps)))))
     (t
      (signal 'termlisp-aldor-error
              '("Unsupported assignment target"))))))

(defun tl-aldor--type-node-p (node)
  "Non-nil when NODE is an `add'/`with' value, label-wrapped or not."
  (let ((n node))
    (while (tl-abn-node-p n 'Label)
      (setq n (nth 2 n)))
    (memq (car-safe n) '(Add With))))

(defun tl-aldor--type-body (node)
  "Return NODE's block body when it is a type-level `add'/`with' value.
LABEL wrappers are stripped first.  Only a Sequence or Define body
qualifies: base types, signatures, and empty blocks yield nil."
  (let ((n node))
    (while (tl-abn-node-p n 'Label)
      (setq n (nth 2 n)))
    (let ((body (and (memq (car-safe n) '(Add With)) (nth 2 n))))
      (cond ((tl-abn-node-p body 'Sequence) body)
            ((tl-abn-node-p body 'Define) body)
            (t nil)))))

(defun tl-aldor--type-expr-p (expr)
  "Non-nil when EXPR is a type-level value rather than a runtime value.
Heuristic: an arrow application, an `add'/`with' block, or a label
around either.  Tuples (bare `Comma') are runtime values and do not
count."
  (let ((found nil))
    (cl-labels ((walk (x)
                  (when (and (consp x) (not found))
                    (cond
                     ((eq (car x) 'Id) nil)
                     ((memq (car x) '(Add With)) (setq found t))
                     ((and (eq (car x) 'Apply)
                           (tl-abn-node-p (nth 1 x) 'Id)
                           (memq (tl-abn-id-name (nth 1 x)) '(-> +->)))
                      (setq found t))
                     (t (walk (car x))
                        (when (consp (cdr x)) (walk (cdr x))))))))
      (walk expr))
    found))

(defun tl-aldor--type-value ()
  "Substitution value for a binding with no runtime content."
  '(quote tl-type-value))

(defun tl-aldor--decl-name (decl)
  "Return the name symbol of the identifier declared by DECL.
A reserved-name definition gets its per-site mangled name."
  (let* ((id (nth 1 decl))
         (name (tl-abn-id-name id))
         (src (and (tl-abn-node-p id 'Id) (tl-aldor--id-srcpos id))))
    (unless name
      (signal 'termlisp-aldor-error
              (list (format "declaration without a name: %S" decl))))
    (let ((emitted (or (and tl-aldor--name-override
                            (cdr (assoc src tl-aldor--name-override)))
                       (and (memq name tl-aldor--reserved-fns)
                            (tl-aldor--mangled-def id))
                       name)))
      (when (and src tl-aldor--positions)
        (puthash emitted src tl-aldor--positions))
      emitted)))

(defun tl-aldor--param-names (params)
  "Return the parameter name symbols of a Lambda PARAMS node."
  (let ((items (cond ((null params) nil)
                     ((tl-abn-node-p params 'Comma) (cdr params))
                     (t (list params)))))
    (mapcar
     (lambda (p)
       (let ((name (cond ((tl-abn-node-p p 'Declare)
                          (tl-abn-id-name (nth 1 p)))
                         ((tl-abn-node-p p 'Id)
                          (tl-abn-id-name p))
                         (t nil))))
         (unless name
           (signal 'termlisp-aldor-error
                   (list (format "Unsupported parameter: %S" p))))
         name))
     items)))

(defun tl-aldor--guard-test-for (head ph)
  "Runtime test for a value of static type HEAD, written over PH.
Only heads with a distinct runtime representation get a test -- these
are what same-arity overloads must be told apart by.  Other types
(collections of the same representation, numbers) fall through to
source-order dispatch."
  (pcase head
    ((or 'Tuple 'Record 'Union) `(vectorp ,ph))
    ('Generator `(or (eq ,ph 'Nil) (consp ,ph)))
    ('String `(stringp ,ph))
    ('Boolean `(booleanp ,ph))
    (_ nil)))

(defun tl-aldor--param-guard-tests (abn params)
  "Dispatch tests for Lambda PARAMS, one per guarded parameter.
Each test is written over the placeholder symbol %p<i>, where i is
the parameter's position; unguarded parameters contribute nothing."
  (let ((items (cond ((null params) nil)
                     ((tl-abn-node-p params 'Comma) (cdr params))
                     (t (list params))))
        (i -1)
        (tests nil))
    (dolist (p items)
      (setq i (1+ i))
      (when (tl-abn-node-p p 'Declare)
        (let* ((head (tl-aldor--sefo-head-name abn (nth 2 p)))
               (test (tl-aldor--guard-test-for
                      head (intern (format "%%p%d" i)))))
          (when test (push test tests)))))
    (nreverse tests)))

(defvar tl-aldor--yield-var nil
  "Dynamically bound to the accumulator variable while lowering a
generator body.  A nil value means the current scope is not one.")

(defvar tl-aldor--generating nil
  "Non-nil while lowering a generator body lazily.
Then `yield' lowers to a suspension node rather than an accumulator
update.")

(defvar tl-aldor--collect-as-generator nil
  "Non-nil when a Collect is lowered where a Generator is expected.")

(defvar tl-aldor--gen-counter 0
  "Counter for fresh state-machine labels and pull variables.")

(defun tl-aldor--gen-fresh (prefix)
  "Return a fresh interned symbol named PREFIX plus a counter."
  (intern (format "%s%d" prefix (cl-incf tl-aldor--gen-counter))))

(defun tl-aldor--expr-assign-names (node)
  "Return the names assigned by expression-position assignments in NODE.
Statement-position assignments -- direct Sequence children and Local
wrappers -- are the sequence lowering's business and are skipped, but
their right-hand sides are still searched.  Nested lambdas collect
their own."
  (let ((names nil))
    (cl-labels ((walk (n statement-p)
                  (when (consp n)
                    (cond
                     ((eq (car n) 'Lambda) nil)
                     ((and (eq (car n) 'Assign)
                           (tl-abn-node-p (nth 1 n) 'Id))
                      (unless statement-p
                        (let ((nm (tl-abn-id-name (nth 1 n))))
                          (when nm (push nm names))))
                      (walk (nth 2 n) nil))
                     ((eq (car n) 'Sequence)
                      (dolist (c (cdr n)) (walk c t)))
                     ((eq (car n) 'Local)
                      (walk (nth 1 n) t))
                     ;; Descend safely: dotted annotation pairs inside
                     ;; the tree must not be treated as child lists.
                     (t (walk (car n) nil)
                        (when (consp (cdr n))
                          (walk (cdr n) nil)))))))
      (walk node nil))
    (nreverse names)))

(defun tl-aldor--prebind-let (names form)
  "Wrap FORM in a Let binding each of NAMES to nil, or return FORM.
Expression-position assignments introduce scratch locals the
sequence-level substitution model cannot see; the enclosing function
binds them as real variables."
  (if names
      `(Let ,(mapcar (lambda (n) (list n nil)) names) ,form)
    form))

(defun tl-aldor--node-position (node)
  "Return the first source position found in NODE or its children.
Annotation cells such as `(name . SYM)' are dotted pairs, not nodes;
they are skipped rather than walked, since reading their cdr as a
child list would signal."
  (cond
   ((not (consp node)) nil)
   ((not (proper-list-p node)) nil)
   ((and (consp (nth 1 node)) (eq (car (nth 1 node)) 'srcpos))
    (cdr (nth 1 node)))
   (t
    (let ((found nil))
      (dolist (child (cdr node))
        (unless found
          (setq found (tl-aldor--node-position child))))
      found))))

(defun tl-aldor--unsupported (node)
  "Signal an error naming unsupported NODE and, when known, its position."
  (let ((pos (tl-aldor--node-position node)))
    (signal 'termlisp-aldor-error
            (list (if pos
                      (format "Unsupported ABN node |%s| at %s:%s:%s"
                              (car-safe node) (nth 0 pos) (nth 1 pos) (nth 2 pos))
                    (format "Unsupported ABN node |%s|" (car-safe node)))))))

(defun tl-aldor--exit-sequence (abn items env no-match)
  "Lower ITEMS as a sequence of tests and statements.
An (Exit (Test COND) VALUE) item is a conditional early result; any
other item runs for its effect, and the final item supplies the
value.  NO-MATCH is the form to evaluate when no exit condition
holds and no final statement supplies a value.  ABN holds the tree;
ENV is the lexical environment."
  (cond
   ((null items) no-match)
   ((and (null (cdr items))
         (not (tl-abn-node-p (car items) 'Exit)))
    (tl-aldor--lower-expr abn (car items) env))
   ((tl-abn-node-p (car items) 'Exit)
    (let ((item (car items)))
      `(if ,(tl-aldor--lower-expr abn (nth 1 item) env)
           ,(tl-aldor--lower-expr abn (nth 2 item) env)
         ,(tl-aldor--exit-sequence abn (cdr items) env no-match))))
   (t
    `(Seq ,(tl-aldor--lower-expr abn (car items) env)
          ,(tl-aldor--exit-sequence abn (cdr items) env no-match)))))

(defun tl-aldor--sequence-items (node)
  "Return the items of a Sequence NODE, or a singleton list."
  (if (tl-abn-node-p node 'Sequence) (cdr node) (list node)))

(defun tl-aldor--lower-select (abn node env)
  "Lower a `Select' NODE: evaluate the test once, then compare cases.
ABN holds the tree and ENV the lexical environment.  `equal' is the
implicit case comparison, so string constants compare by content and
symbols and numbers still compare by value."
  (let* ((test (nth 1 node))
         (items (tl-aldor--sequence-items (nth 2 node)))
         (var (tl-aldor--gen-fresh "%select")))
    `(Let ((,var ,(tl-aldor--lower-expr abn test env)))
       ,(tl-aldor--select-body abn items var env nil))))

(defun tl-aldor--select-constant (abn node env)
  "Lower select case constant NODE.
Integer and string literals keep their value; any other identifier
is a symbolic constant and is quoted.  ABN is the tree, ENV the
environment."
  (cond
   ((tl-abn-node-p node 'LitInteger) (string-to-number (nth 1 node)))
   ((tl-abn-node-p node 'LitFloat) (string-to-number (nth 1 node)))
   ((tl-abn-node-p node 'LitString) (nth 1 node))
   ((tl-abn-node-p node 'Id)
    (let ((name (tl-abn-id-name node)))
      (cond ((null name) (tl-aldor--lower-expr abn node env))
            ((string-match-p "\\`[0-9]+\\'" (symbol-name name))
             (string-to-number (symbol-name name)))
            ((eq name 'true) 'True)
            ((eq name 'false) 'False)
            (t (list 'quote name)))))
   (t (tl-aldor--lower-expr abn node env))))

(defun tl-aldor--select-body (abn items var env no-match)
  "Lower select ITEMS against the already evaluated VAR.
ABN and ENV supply the tree and lexical environment; NO-MATCH is the
value when no case matches."
  (cond
   ((null items) no-match)
   ((and (null (cdr items))
         (not (tl-abn-node-p (car items) 'Exit)))
    (tl-aldor--lower-expr abn (car items) env))
   ((tl-abn-node-p (car items) 'Exit)
    (let ((item (car items)))
      `(if (equal ,var ,(tl-aldor--select-constant abn (nth 1 item) env))
           ,(tl-aldor--lower-expr abn (nth 2 item) env)
         ,(tl-aldor--select-body abn (cdr items) var env no-match))))
   (t
    `(Seq ,(tl-aldor--lower-expr abn (car items) env)
          ,(tl-aldor--select-body abn (cdr items) var env no-match)))))

(defun tl-aldor--raise-domain-name (expr)
  "Return the domain name raised by EXPR, or nil.
An exception may be a bare domain identifier or a parameterized
domain application such as `ZeroDivide(Integer)'."
  (cond ((tl-abn-node-p expr 'Id) (tl-abn-id-name expr))
        ((and (tl-abn-node-p expr 'Apply)
              (tl-abn-node-p (nth 1 expr) 'Id))
         (tl-abn-id-name (nth 1 expr)))
        (t nil)))

(defun tl-aldor--lower-raise (abn expr env)
  "Lower `Raise' EXPR to a throw caught by the enclosing `Try'.
The exception record carries the raised domain name and its category
chain so an except clause can decide `E has C' at runtime.  ABN
holds the tree and ENV the lexical environment."
  (if (and tl-aldor--exception-var
           (tl-abn-node-p expr 'Id)
           (eq (tl-abn-id-name expr) (car tl-aldor--exception-var)))
      ;; `throw E' inside a handler re-raises the original exception.
      (list 'Throw 'tl-raise (cdr tl-aldor--exception-var))
    (let* ((name (tl-aldor--raise-domain-name expr))
           (domain (and name (gethash name tl-aldor--domains)))
           (categories (and domain (tl-aldor--category-chain domain))))
      (if name
          `(Throw tl-raise
                  (Record 'raise (quote ,name) (quote ,categories)))
        `(Throw tl-raise
                (Record 'raise ,(tl-aldor--lower-expr abn expr env) '()))))))

(defun tl-aldor--lower-except (abn node id var env)
  "Lower an except clause NODE.
ID is the exception identifier, VAR the IR variable holding the
raised record, ABN and ENV the tree and lexical environment.  A
clause that falls through re-raises the original exception."
  (let* ((items (and node (tl-aldor--sequence-items node)))
         (tl-aldor--exception-var (cons id var))
         (env (cons (cons id `(Field ,var 1)) env)))
    (tl-aldor--exit-sequence abn items env (list 'Throw 'tl-raise var))))

(defun tl-aldor--lower-try (abn node env)
  "Lower `Try' NODE using Catch, Throw, and UnwindProtect.
ABN holds the tree and ENV the lexical environment.  The handler is
evaluated outside the catch so an exception raised by a handler
propagates to the enclosing try."
  (let* ((expr (nth 1 node))
         (id-node (nth 2 node))
         (except (nth 3 node))
         (always (nth 4 node))
         (id (and (tl-abn-node-p id-node 'Id) (tl-abn-id-name id-node)))
         (result (tl-aldor--gen-fresh "%try"))
         (raised (tl-aldor--gen-fresh "%raised"))
         (protected
          `(Let ((,result
                  (Catch tl-raise
                    (Record 'ok ,(tl-aldor--lower-expr abn expr env)))))
             (if (eq (Field ,result 0) 'ok)
                 (Field ,result 1)
               ,(if id
                    `(Let ((,raised ,result))
                       ,(tl-aldor--lower-except
                         abn except id raised env))
                  (list 'Throw 'tl-raise result)))))
         (cleanup (and always
                       (tl-aldor--lower-expr abn always env))))
    (if cleanup
        (list 'UnwindProtect protected cleanup)
      protected)))

(defun tl-aldor--lower-expr (abn expr env &optional expected)
  "Lower expression EXPR to a termlisp form.
ABN is the enclosing `tl-abn'; ENV is an alist mapping names in scope
to their lowered substitution forms (parameters map to themselves).
EXPECTED, when given, is the type expression the surrounding context
expects, used to disambiguate overloaded operations by result type."
  (unless (consp expr)
    (signal 'termlisp-aldor-error
            (list (format "Not an expression: %S" expr))))
  (pcase (car expr)
    ('Id (tl-aldor--lower-id expr env))
    ('LitInteger (string-to-number (nth 1 expr)))
    ('LitFloat (string-to-number (nth 1 expr)))
    ('LitString (nth 1 expr))
    ;; Boolean connectives, wrapped or bare.
    ('Test (tl-aldor--lower-expr abn (nth 1 expr) env))
    ('Not (list 'not (tl-aldor--lower-expr abn (nth 1 expr) env)))
    ('And (cons 'and (mapcar (lambda (e) (tl-aldor--lower-expr abn e env))
                             (cdr expr))))
    ('Or (cons 'or (mapcar (lambda (e) (tl-aldor--lower-expr abn e env))
                           (cdr expr))))
    ('If (tl-aldor--lower-if abn expr env))
    ('Apply (tl-aldor--lower-apply abn expr env expected))
    ('Lambda (tl-aldor--lower-lambda abn expr env))
    ('Label (tl-aldor--lower-expr abn (nth 2 expr) env))
    ;; `x$T', `x::T', `x@T', `x pretend T': representation-preserving
    ;; selection and coercion evaluate the value itself.  A qualifier
    ;; naming a domain may still select that domain's operation
    ;; (`eof$Character'), which is not a value but an exported name.
    ('Qualify
     (or (tl-aldor--qualified-target abn expr)
         (tl-aldor--lower-expr abn (nth 1 expr) env)))
    ((or 'CoerceTo 'RestrictTo 'PretendTo)
     (tl-aldor--lower-expr abn (nth 1 expr) env))
    ('Assign (tl-aldor--lower-expr-assign abn expr env))
    ('Sequence (tl-aldor--lower-sequence abn expr env))
    ('Repeat (tl-aldor--lower-expr-repeat abn expr env))
    ('Generate (tl-aldor--lower-generate abn expr env))
    ;; `yield e' inside generate conses onto the accumulator; outside
    ;; one there is no generator to feed.
    ('Yield
     (cond (tl-aldor--generating
            (list 'Yield (tl-aldor--lower-expr abn (nth 1 expr) env)))
           ((not tl-aldor--yield-var)
            (signal 'termlisp-aldor-error '("yield outside a generator")))
           (t
            (list 'Setq tl-aldor--yield-var
                  (list 'Cons (tl-aldor--lower-expr abn (nth 1 expr) env)
                        tl-aldor--yield-var)))))
    ('Collect (tl-aldor--lower-collect abn expr env))
    ('Break (tl-aldor--lower-jump 'Break))
    ('Iterate (tl-aldor--lower-jump 'Iterate))
    ;; A tuple value `(a, b, c)' builds a record-shaped vector, the
    ;; same runtime representation records use.
    ('Comma (cons 'Record
                  (mapcar (lambda (e) (tl-aldor--lower-expr abn e env))
                          (cdr expr))))
    ;; `T has C' is decided from the collected domain table.
    ('Has (tl-aldor--lower-has abn expr))
    ;; `expr where defs' binds the local defines around the expression.
    ('Where (tl-aldor--lower-where abn expr env))
    ;; `let defs in expr' is the same shape with a context field.
    ('Let (let ((ctx (nth 1 expr))
                (body (nth 2 expr)))
            (tl-aldor--lower-where
             abn
             (cons 'Where
                   (append (if (tl-abn-node-p ctx 'Sequence)
                               (cdr ctx)
                             (list ctx))
                           (list body)))
             env)))
    ;; Wrappers whose value is the child's value.
    ((or 'Paren 'Do 'Documented 'Hide 'Fix 'Builtin 'Default 'DDefine)
     (tl-aldor--lower-expr abn (nth 1 expr) env))
    ('Unit nil)
    ('Free (tl-aldor--lower-free abn expr env))
    ('Fluid (tl-aldor--lower-free abn expr env))
    ('PLambda (tl-aldor--lower-lambda abn expr env))
    ;; Macro definitions have no runtime value.
    ((or 'MDefine 'MLambda) nil)
    ;; A missing child is a syntactic placeholder; in expression
    ;; position it contributes no value.
    ('Nothing nil)
    ;; A path that cannot be reached aborts the computation.
    ('Never '(error "never"))
    ('Select (tl-aldor--lower-select abn expr env))
    ('Try (tl-aldor--lower-try abn expr env))
    ;; A type-level exception restriction keeps its underlying type.
    ('Except (tl-aldor--lower-expr abn (nth 1 expr) env))
    ('Raise (tl-aldor--lower-raise abn (nth 1 expr) env))
    ;; `delay e' is a memoized thunk; `Force' is its only consumer.
    ('Delay (list 'Delay (tl-aldor--lower-expr abn (nth 1 expr) env)))
    ;; The parser never constructs Quote, but an old ABN file may.
    ('Quote (tl-aldor--unsupported expr))
    ;; `assert c' checks at runtime.
    ('Assert `(if ,(tl-aldor--lower-expr abn (nth 1 expr) env)
                  nil
                (error "assertion failed")))
    ;; `goto L' arms the enclosing labeled dispatch and jumps.
    ('Goto (let ((target (tl-abn-id-name (nth 1 expr))))
             (unless target
               (signal 'termlisp-aldor-error '("goto without a target")))
             `(Seq (Setq %pc (quote ,target))
                   (Throw tl-seq-next nil))))
    ;; `return e' throws to the enclosing function's catch, which the
    ;; define/lambda lowering installs when the body contains return.
    ('Return (list 'Throw 'tl-fn-return
                   (if (nth 1 expr)
                       (tl-aldor--lower-expr abn (nth 1 expr) env)
                     nil)))
    ;; `ref e' is a one-slot mutable cell (a Ref value); dereference and
    ;; assignment go through the cell.
    ('Reference (list 'NewRef (tl-aldor--lower-expr abn (nth 1 expr) env)))
    (_ (tl-aldor--unsupported expr))))

(defun tl-aldor--lower-free (abn expr env)
  "Lower a Free/Fluid NODE to its children's values.
ABN is the tree EXPR came from; ENV is the lexical environment."
  (let ((args (cdr expr)))
    (cond ((null args) nil)
          ((null (cdr args)) (tl-aldor--lower-expr abn (car args) env))
          (t (cons 'Record
                   (mapcar (lambda (e) (tl-aldor--lower-expr abn e env))
                           args))))))

(defun tl-aldor--lower-id (id env &optional arity)
  "Lower Id ID given environment ENV.
ARITY, when given, keeps an operation that this call's argument count
does not match from capturing the name, so a same-named imported or
local definition is used instead."
  (let ((cell (tl-abn-id-name-cell id)))
    (unless cell
      (signal 'termlisp-aldor-error
              (list (format "Identifier without a name: %S" id))))
    (let* ((name (cdr cell))
           (hit (and name (assq name env))))
      (cond (hit (cdr hit))
            ;; A domain-level variable lives in a shared cell.
            ((cdr (assq name tl-aldor--domain-vars))
             (list 'Field (cdr (assq name tl-aldor--domain-vars)) 0))
            ;; Numeric literals are identifiers in Aldor and always
            ;; lower to integers, even when a domain exports a value
            ;; of the same spelling (`0', `1').
            ((string-match-p "\\`[0-9]+\\'" (symbol-name name))
             (string-to-number (symbol-name name)))
            ;; A domain or category operation resolved through its
            ;; definition source position and the current imports.
            ((tl-aldor--op-target id arity))
            ;; A prelude domain/category used as a value.
            ((tl-aldor--domain-id-p id) (list 'quote name))
            ;; A reserved prelude operator: a definition of it is
            ;; renamed per site, every other use is the prelude one.
            ((eq name '<<)
             (or (tl-aldor--mangled-def id) 'tl-output-<<))
            ((memq name '(empty? first rest))
             (or (tl-aldor--mangled-def id)
                 (cdr (assq name '((empty? . ListEmpty)
                                   (first . ListFirst)
                                   (rest . ListRest))))))
            ;; `S empty' (an imported prelude value, no source position)
            ;; is the empty List; a program's own `empty' keeps its name.
            ((eq name 'empty)
             (let ((syme (tl-abn-id-syme id)))
               (if (and syme (not (assq 'srcpos syme))) 'Nil 'empty)))
            ((and (memq name '(stdout newline space eof stdin
                                      fileRead fileWrite))
                  (not (memq name tl-aldor--user-functions)))
             (cdr (assq name '((stdout . tl-stdout) (newline . tl-newline)
                               (space . tl-space) (eof . tl-eof)
                               (stdin . tl-stdin)
                               (fileRead . tl-file-read)
                               (fileWrite . tl-file-write)))))
            ((string-match-p "\\`[0-9]+\\'" (symbol-name name))
             (string-to-number (symbol-name name)))
            (t (tl-aldor--op-name name))))))

(defun tl-aldor--domain-id-p (id)
  "Non-nil when Id ID names a prelude domain or category.
Such an id is a type used as a runtime value; it is represented by
its name symbol."
  (let ((syme (tl-abn-id-syme id)))
    (and syme
         (not (assq 'type syme))
         (not (assq 'srcpos syme))
         (let ((exp (assq 'exporter syme)))
           (and exp (assq 'lib (cdr exp)))))))

(defun tl-aldor--type-data (abn node)
  "Render type expression NODE as quoted data."
  (cond ((tl-abn-node-p node 'Id) (tl-abn-id-name node))
        ((tl-abn-node-p node 'Apply)
         (cons (tl-aldor--type-data abn (nth 1 node))
               (mapcar (lambda (a) (tl-aldor--type-data abn a))
                       (cddr node))))
        (t (car-safe node))))

(defun tl-aldor--op-name (name)
  "Map Aldor operator NAME to its termlisp name.
A name the current program defines itself is kept unchanged."
  (if (memq name tl-aldor--user-functions)
      name
    (let ((mapped (assoc (symbol-name name) tl-aldor--ops)))
      (if mapped (cdr mapped) name))))

;;; Type-directed Record/Union support.  Syme annotations in the tree
;;; are spliced; symes inside the sefo table carry raw (ref . N) cells.

(defun tl-aldor--syme-ref-cell (syme key)
  "Return SYME's KEY annotation cell when it is a (ref . N) cell."
  (let ((cell (cdr (assq key syme))))
    (and (consp cell) (eq (car cell) 'ref) cell)))

(defun tl-aldor--raw-id-syme (abn id)
  "Return the syme alist of Id ID inside an unresolved sefo of ABN.
Tree ids carry an already-spliced syme; sefo ids carry (syme ref . N)."
  (let ((ann (assq 'syme (cdr id))))
    (when (consp ann)
      (if (and (consp (cdr ann)) (eq (cadr ann) 'ref) (integerp (cddr ann)))
          (aref (tl-abn-symes abn) (cddr ann))
        (cdr ann)))))

(defun tl-aldor--unwrap-type (node)
  "Strip Define/Label/Declare wrappers from type NODE, recursively."
  (while (memq (car-safe node) '(Define Label Declare))
    (setq node (nth 2 node)))
  node)

(defun tl-aldor--sefo-head-name (abn sefo)
  "Return the head symbol name of type SEFO, or nil.
An Apply's head Id names the constructor; a bare Id names the type
itself.  Ids inside a sefo may carry an unresolved (syme ref . N)
annotation, which is followed through ABN's syme table."
  (setq sefo (tl-aldor--unwrap-type sefo))
  (cond
   ((tl-abn-node-p sefo 'Apply)
    (let ((head (nth 1 sefo)))
      (when (tl-abn-node-p head 'Id)
        (let ((syme (tl-aldor--raw-id-syme abn head)))
          (or (and syme (tl-abn-syme-name syme))
              (tl-abn-id-name head))))))
   ((tl-abn-node-p sefo 'Id)
    (let ((syme (tl-aldor--raw-id-syme abn sefo)))
      (or (and syme (tl-abn-syme-name syme))
          (tl-abn-id-name sefo))))))

(defun tl-aldor--sefo-declares (sefo)
  "Return the field Declare children of a Record/Union type SEFO."
  (setq sefo (tl-aldor--unwrap-type sefo))
  (when (tl-abn-node-p sefo 'Apply)
    (cl-remove-if-not (lambda (x) (tl-abn-node-p x 'Declare)) (cddr sefo))))

(defun tl-aldor--sefo-to-type (abn sefo)
  "Convert an ABN type sefo to a graph type node (constructor names only)."
  (setq sefo (tl-aldor--unwrap-type sefo))
  (cond
   ((tl-abn-node-p sefo 'Apply)
    (let ((h (tl-aldor--sefo-head-name abn sefo)))
      (tl-tcon (or h 'Unknown)
               (mapcar (lambda (a) (tl-aldor--sefo-to-type abn a))
                       (cddr sefo)))))
   ((tl-abn-node-p sefo 'Id)
    (tl-tcon (or (tl-aldor--sefo-head-name abn sefo) 'Unknown) nil))
   (t (tl-tcon 'Unknown nil))))

(defun tl-aldor--prelude-overload-scheme (name)
  "Return the prelude scheme whose parameter distinguishes overload NAME."
  (let ((a (tl-fresh-tvar)) (w (tl-fresh-tvar)))
    (pcase name
      ('empty? (tl-tscheme (list a)
                           (tl-tarrow (tl-tcon 'List (list a)) (tl-tbool))))
      ('first (tl-tscheme (list a)
                          (tl-tarrow (tl-tcon 'List (list a)) a)))
      ('rest (tl-tscheme (list a)
                         (tl-tarrow (tl-tcon 'List (list a))
                                    (tl-tcon 'List (list a)))))
      ('<< (tl-tscheme (list w a)
                       (tl-tarrow w (tl-tarrow a w)))))))

(defun tl-aldor--prelude-overload-target (name)
  "The runtime/inlined target for the prelude overload NAME."
  (cdr (assq name '((<< . tl-output-<<) (empty? . ListEmpty)
                    (first . ListFirst) (rest . ListRest)))))

(defun tl-aldor--overload-operand-index (name)
  "Which argument of NAME distinguishes the overload (the value operand)."
  (if (eq name '<<) 1 0))

(defun tl-aldor--array-index-ir (arr-ty index-ir)
  "Return INDEX-IR adjusted for zero-based Lisp indexing of ARR-TY.
Aldor's Array is 1-based; PrimitiveArray, String and Vector are
0-based, so only Array indexes are shifted."
  (if (eq arr-ty 'Array)
      (list '- index-ir 1)
    index-ir))

(defun tl-aldor--tuple-valued-p (abn node)
  "Non-nil when NODE yields a tuple (multiple) value."
  (or (tl-abn-node-p node 'Comma)
      (let ((ty (tl-aldor--expr-type-sefo abn node)))
        (and ty
             (or (tl-abn-node-p (tl-aldor--unwrap-type ty) 'Comma)
                 (eq (tl-aldor--sefo-head-name abn ty) 'Comma))))
      (and (tl-abn-node-p node 'Apply)
           (let ((h (nth 1 node)))
             (and (tl-abn-node-p h 'Id)
                  (memq (tl-abn-id-name h) tl-aldor--tuple-fns))))))

(defun tl-aldor--bracket-p (node)
  "Non-nil when NODE is an Aldor bracket expression.
Brackets parse as an application of the head `bracket', both for
literals `[a, b]' and comprehensions `[x for i in r]'."
  (and (tl-abn-node-p node 'Apply)
       (tl-abn-node-p (nth 1 node) 'Id)
       (eq (cdr (tl-abn-id-name-cell (nth 1 node))) 'bracket)))

(defun tl-aldor--wrap-array-literal (abn decl rhs-node rhs)
  "Wrap lowered RHS in ListToVector when DECL declares an Array literal.
A bracket expression lowers to a Cons chain, but Aldor's Array is a
mutable vector, so an Array-typed literal is converted once built."
  (if (and (tl-abn-node-p decl 'Declare)
           (eq (tl-aldor--sefo-head-name abn (nth 2 decl)) 'Array)
           (tl-aldor--bracket-p rhs-node))
      (list 'ListToVector rhs)
    rhs))

(defun tl-aldor--sefo-id-name (abn id)
  "Return the declared name of Id ID inside a sefo of ABN."
  (let ((syme (tl-aldor--raw-id-syme abn id)))
    (or (and syme (tl-abn-syme-name syme))
        (tl-abn-id-name id))))

(defun tl-aldor--decl-index (abn declares name)
  "Return the 0-based index of field NAME among DECLARES, or nil."
  (cl-position name declares
               :key (lambda (d) (tl-aldor--sefo-id-name abn (nth 1 d)))))

(defun tl-aldor--fun-param-names (abn sefo)
  "Return the parameter names of arrow type SEFO."
  (when (eq (tl-aldor--sefo-head-name abn sefo) '->)
    (let ((params (nth 2 sefo)))
      (when (tl-abn-node-p params 'Comma)
        (setq params (cdr params)))
      (when (memq (car-safe params) '(Declare Id))
        (setq params (list params)))
      (mapcar (lambda (d) (tl-aldor--sefo-id-name abn (nth 1 d)))
              (cl-remove-if-not (lambda (d) (tl-abn-node-p d 'Declare))
                                params)))))

(defun tl-aldor--fun-param-types (abn sefo)
  "Return the declared parameter type sefos of arrow type SEFO."
  (when (eq (tl-aldor--sefo-head-name abn sefo) '->)
    (let ((params (nth 2 sefo)))
      (when (tl-abn-node-p params 'Comma)
        (setq params (cdr params)))
      (when (memq (car-safe params) '(Declare Id))
        (setq params (list params)))
      (mapcar (lambda (d)
                (cond ((tl-abn-node-p d 'Declare) (nth 2 d))
                      ;; Monomorphized reference arrow types drop the
                      ;; parameter declarations and keep bare type Ids.
                      ((tl-abn-node-p d 'Id) d)
                      (t d)))
              (cl-remove-if-not (lambda (d)
                                  (or (tl-abn-node-p d 'Declare)
                                      (tl-abn-node-p d 'Id)))
                                params)))))

(defun tl-aldor--arrow-branch-index (abn syme declares)
  "Return the index in DECLARES matching SYME's first parameter type.
SYME's arrow type is monomorphized at the call site, so its first
parameter type names the branch the payload belongs to even when the
payload expression itself (a literal, say) carries no type."
  (let* ((ty (and syme (tl-abn-syme-type abn syme)))
         (ptypes (and ty (tl-aldor--fun-param-types abn ty)))
         (pname (and ptypes (car ptypes)
                     (tl-aldor--sefo-head-name abn (car ptypes)))))
    (and pname
         (cl-position pname declares
                      :key (lambda (d)
                             (tl-aldor--sefo-head-name abn (nth 2 d)))))))

(defun tl-aldor--syme-owner-sefo (abn syme)
  "Return the type sefo of the domain exporting SYME, or nil.
A reference ABN stores an index into the sefo table; the built-in
scope pass writes the domain type expression (or an archive library
cell for a prelude name) directly."
  (let ((owner (and syme (tl-abn-syme-exporter abn syme))))
    (and (consp owner)
         (symbolp (car owner))
         owner)))

(defun tl-aldor--resolve-type-alias (abn ty)
  "Follow Id type aliases in TY until a structural type is reached."
  (let ((n 0))
    (while (< n 8)
      (setq ty (tl-aldor--unwrap-type ty))
      (if (tl-abn-node-p ty 'Id)
          (let* ((syme (tl-aldor--raw-id-syme abn ty))
                 (next (and syme (tl-abn-syme-type abn syme)))
                 (next-kind (and next
                                 (memq (tl-aldor--type-kind next)
                                       '(With Add)))))
            (if (and (tl-abn-node-p next)
                     (not (equal next ty))
                     ;; An inline domain body (`D: with {...} == add {...}')
                     ;; describes D itself, not an alias for another type,
                     ;; and a domain's `-- Domain --' marker is not a type
                     ;; expression to follow.
                     (not next-kind))
                (setq ty next
                      n (1+ n))
              (setq n 8)))
        (setq n 8)))
    ty))

(defun tl-aldor--recv-var-name (recv)
  "Return the variable name a receiver chain RECV bottoms out in.
Coercion wrappers (`rep(s)', `s pretend T') and array projections
(`f(i)' inside `f(i)(j) := v') are stripped to the innermost Id,
which names the variable holding the value.  Returns nil when the
receiver is not built around a plain identifier."
  (let ((n recv))
    (while (and (consp n)
                (memq (car n) '(PretendTo RestrictTo CoerceTo Qualify
                                     Apply))
                (consp (cdr n)))
      (setq n (nth 1 n)))
    (and (tl-abn-node-p n 'Id) (tl-abn-id-name n))))

(defun tl-aldor--expr-type-sefo (abn node)
  "Return the static type sefo of expression NODE when recoverable.
Head-first applications take the result type of the head's arrow
type; recv-first projections take the selected field's declared
type; coercions pass through to the target; other nodes qualify
only when they carry a resolved identifier.  The built-in scope pass
also splices a `type' annotation onto non-Id expressions, which the
reference reader carries in a syme instead."
  (or (and (not (tl-abn-node-p node 'Assign))
           (tl-aldor-scope--node-type node))
      (cond
       ((tl-abn-node-p node 'Id)
        (let ((syme (tl-abn-id-syme node)))
          (and syme (tl-abn-syme-type abn syme))))
       ((memq (car node) '(PretendTo RestrictTo CoerceTo Qualify))
        (nth 2 node))
       ((tl-abn-node-p node 'Apply)
        (let* ((head (cadr node))
               (syme (and (tl-abn-node-p head 'Id) (tl-abn-id-syme head)))
               (ty (and syme (tl-abn-syme-type abn syme)))
               (local-res (and (tl-abn-node-p head 'Id)
                               (cdr (assq (tl-abn-id-name head)
                                          tl-aldor--local-fn-results))))
               (owner (tl-aldor--expr-type-sefo abn head)))
          (cond
           ((and ty (eq (tl-aldor--sefo-head-name abn ty) '->))
            (nth 3 ty))
           (local-res local-res)
           ;; A computed function value of arrow type: take its result.
           ((and owner (eq (tl-aldor--sefo-head-name abn owner) '->))
            (nth 3 owner))
           ;; Array indexing `a(i)' takes the element type of the array.
           ((and owner
                 (let ((resolved (tl-aldor--resolve-type-alias abn owner)))
                   (and (tl-abn-node-p resolved 'Apply)
                        (memq (tl-aldor--sefo-head-name abn resolved)
                              '(PrimitiveArray PackedPrimitiveArray ArrayType
                                Array Vector String))
                        (nth 2 resolved))))
            (let ((resolved (tl-aldor--resolve-type-alias abn owner)))
              (nth 2 resolved)))
           ((and (= (length node) 3)
                 (tl-abn-node-p (nth 2 node) 'Id))
            (let* ((resolved (and owner
                                  (tl-aldor--resolve-type-alias abn owner)))
                   (declares (and resolved
                                  (tl-aldor--sefo-declares resolved)))
                   (idx (and declares
                             (tl-aldor--decl-index
                              abn declares
                              (tl-abn-id-name (nth 2 node))))))
              (and idx (tl-aldor--unwrap-type (nth 2 (nth idx declares))))))))))))

(defun tl-aldor--union-owner-sefo (abn)
  "Return the Union sefo a syme named `union' is exported by, or nil.
The `union' special can appear at a use site without a resolved syme;
a file-level syme of the same name with an exporter cell still points
at the union type it belongs to.  Ambiguity yields nil."
  (let ((symes (tl-abn-symes abn))
        owners)
    (dotimes (i (length symes))
      (let ((s (aref symes i)))
        (when (eq (cdr (assq 'name s)) 'union)
          (let ((owner (tl-aldor--syme-owner-sefo abn s)))
            (when (and owner (not (member owner owners)))
              (push owner owners))))))
    (when (and (consp owners) (null (cdr owners)))
      (car owners))))

(defun tl-aldor--union-payload-index (abn declares payload)
  "Return the branch index of DECLARES that holds PAYLOAD's value.
Aldor picks the branch from the payload's static type; when that type
is unavailable, an identifier named like a tag selects it directly, and
a literal selects the branch named after its default type."
  (let* ((ptype (tl-aldor--expr-type-sefo abn payload))
         (pname (or (and ptype (tl-aldor--sefo-head-name abn ptype))
                    (cond ((tl-abn-node-p payload 'LitInteger) 'Integer)
                          ((tl-abn-node-p payload 'LitFloat) 'Float)
                          ((tl-abn-node-p payload 'LitString) 'String)
                          ((tl-abn-node-p payload 'LitChar) 'Character)))))
    (or (and pname
             (cl-position pname declares
                          :key (lambda (d)
                                 (tl-aldor--sefo-head-name
                                  abn (nth 2 d)))))
        ;; The `nil' literal reads as a nameless identifier, matching
        ;; the nil-named tag exactly.
        (and (tl-abn-node-p payload 'Id)
             (tl-aldor--decl-index abn declares
                                   (tl-abn-id-name payload))))))

(defun tl-aldor--union-bracket-tag (abn syme owner)
  "Return the branch tag name of a union bracket head SYME.
SYM is exported by the union type OWNER; the branch is the name of the
first parameter of the bracket function's original (per-branch) type."
  (let* ((orig (tl-abn-syme-original abn syme))
         (orig-type (and orig (tl-abn-syme-type abn orig)))
         (tag (car (tl-aldor--fun-param-names abn orig-type))))
    (unless (and tag (tl-aldor--sefo-declares owner))
      (signal 'termlisp-aldor-error
              '("union bracket without an identifiable branch")))
    tag))

(defun tl-aldor--instance-of-key (key)
  "Return the instance denoted by type KEY, or nil.
KEY is what `tl-aldor--type-key' returns: a symbol for a bare type or
a cons of a head name and argument keys.  A type parameter bound by
the enclosing instance resolves to the instance of its actual
argument."
  (when key
    (let* ((name (if (consp key) (car key) key))
           (args (and (consp key) (cdr key)))
           (bound (or (cdr (assq name tl-aldor--instance-env))
                      (cdr (assq name tl-aldor--import-env)))))
      (cond
       ((tl-aldor-instance-p bound) bound)
       ((and (symbolp bound)
             (tl-aldor-instance-p (tl-aldor--instance-for-key bound)))
        (tl-aldor--instance-for-key bound))
       ((gethash name tl-aldor--domains)
        (let ((domain (gethash name tl-aldor--domains)))
          (cond
           (args
            (when (= (length args)
                     (length (tl-aldor-domain-params domain)))
              (tl-aldor--instance-for domain args)))
           ((null (tl-aldor-domain-params domain))
            (tl-aldor--instance-for domain nil))
           (t nil))))
       (t nil)))))

(defun tl-aldor--type-instance (abn node)
  "Return the instance of the static type of NODE, or nil.
ABN holds the resolved tables."
  (let* ((ty (tl-aldor--resolve-type-alias
              abn (tl-aldor--expr-type-sefo abn node)))
         (key (and ty (tl-aldor--type-key abn ty))))
    (tl-aldor--instance-of-key key)))

(defun tl-aldor--element-op-target (abn recv op arity)
  "Return the emitted name of OP for the value RECV, or nil.
`a.i' selects through the receiver type's `apply', and `a.i := v'
writes through its `set!' or `set!'; OP names that operation.  A type
with an installed archive but no body in this file contributes the
bare operation name, which the verifier accepts as external."
  (let* ((inst (tl-aldor--type-instance abn recv)))
    (cond
     ((and (tl-aldor-instance-p inst)
           (tl-aldor--instance-has-op-p inst op))
      (tl-aldor--instance-op inst op nil arity))
     ((and (tl-aldor-instance-p inst)
           (assq op (tl-aldor-asy-exports
                     (tl-aldor-instance-domain inst))))
      ;; The operation comes from an inherited category whose body the
      ;; archive holds; only its plain name is visible here.
      op)
     ((tl-aldor--type-key
       abn (tl-aldor--resolve-type-alias
            abn (tl-aldor--expr-type-sefo abn recv)))
      op)
     (t nil))))


(defun tl-aldor--operand-op-target (abn args op arity)
  "Return the emitted name of OP resolved through the first operand.
Aldor permits calling an operation by prefix application, as in
`namer dispatcher td', when the operand's static type exports it.
ARGS are the call's argument nodes, ARITY their count."
  (let* ((first (car args))
         (inst (and first (tl-aldor--type-instance abn first))))
    (and (tl-aldor-instance-p inst)
         (tl-aldor--instance-has-op-p inst op)
         (tl-aldor--instance-accepts-arity-p inst op arity)
         (tl-aldor--instance-op inst op nil arity))))

(defun tl-aldor--domain-value-call-target (ty-name op-name)
  "Return the `apply' operation for a domain value, or nil.
TY-NAME is the value's domain when the type is resolved; OP-NAME is
the name of the operand, which finds the instance that defines it when
an Aldor `%' self type did not resolve.  Applying a domain value,
`r(args)', means `apply(r, args)'."
  (let* ((domain (and ty-name (gethash ty-name tl-aldor--domains)))
         (inst (and domain
                    (or (cdr (assq ty-name tl-aldor--instance-env))
                        (cdr (assq ty-name tl-aldor--import-env)))))
         (inst (or inst (and domain
                             (null (tl-aldor-domain-params domain))
                             (tl-aldor--instance-for domain nil))))
         (inst (or (and inst
                        (tl-aldor--instance-has-op-p inst 'apply)
                        inst)
                   (and op-name
                        (cl-loop
                         for binding in (append tl-aldor--instance-env
                                                tl-aldor--import-env)
                         for candidate = (cdr binding)
                         when (and (tl-aldor-instance-p candidate)
                                   (tl-aldor--instance-has-op-p
                                    candidate op-name)
                                   (tl-aldor--instance-has-op-p
                                    candidate 'apply))
                         return candidate)))))
    (and (tl-aldor-instance-p inst)
         (tl-aldor--instance-op inst 'apply))))

(defun tl-aldor--try-projection (abn node env)
  "Lower receiver.tag APPLY NODE if it is a Record/Union projection.
Return the lowered form, or nil when NODE is an ordinary application.
The receiver may be any expression: its static type supplies the
owner, and a nested projection receiver is handled recursively."
  (let ((kids (cdr node)))
    (when (and (= (length kids) 2)
               (tl-abn-node-p (cadr kids) 'Id))
      (let* ((recv (car kids))
             (tag (cadr kids))
             (ty (tl-aldor--resolve-type-alias
                  abn (tl-aldor--expr-type-sefo abn recv)))
             (ty-name (and ty (tl-aldor--sefo-head-name abn ty))))
        (when (memq ty-name '(Record Union))
          (let* ((tag-name (tl-abn-id-name tag))
                 (idx (and ty
                           (tl-aldor--decl-index
                            abn (tl-aldor--sefo-declares ty) tag-name))))
            ;; A tag that is not a field is an enumeration value used
            ;; as a selector (`r.s'); that is an ordinary `apply'.
            (when idx
              ;; Record fields sit at their declaration index; a union
              ;; value is [tag payload], so its payload is at slot 1.
              `(Field ,(tl-aldor--lower-expr abn recv env)
                      ,(if (eq ty-name 'Union) 1 idx)))))))))

(defun tl-aldor--lower-if (abn node env)
  "Lower |If| NODE given environment ENV.
A missing or nil else branch -- Aldor's `if c then b;' -- lowers to
a literal nil."
  (let ((kids (cdr node)))
    (unless (memq (length kids) '(2 3))
      (signal 'termlisp-aldor-error
              (list (format "Malformed if: %d branches" (length kids)))))
    (let* ((cond-node (car kids))
           (condition (if (tl-abn-node-p cond-node 'Test)
                          (nth 1 cond-node)
                        cond-node))
           (then (nth 1 kids))
           (else (nth 2 kids)))
      `(if ,(tl-aldor--lower-expr abn condition env)
           ,(if then (tl-aldor--lower-expr abn then env) nil)
         ,(if else (tl-aldor--lower-expr abn else env) nil)))))

(defun tl-aldor--lower-apply (abn node env &optional expected)
  "Lower |Apply| NODE given environment ENV.
EXPECTED, when given, is the type expression the surrounding context
expects from the result, which selects an overloaded operation by its
result type."
  (let ((kids (cdr node)))
    (when (null kids)
      (signal 'termlisp-aldor-error '("apply without a function")))
    (let* ((head (car kids))
           (args (cdr kids))
           (head-id-p (tl-abn-node-p head 'Id))
           (head-name (and head-id-p (cdr (tl-abn-id-name-cell head))))
           (head-syme (and head-id-p (tl-abn-id-syme head)))
           (owner (or (and head-syme (tl-aldor--syme-owner-sefo abn head-syme))
                      ;; The built-in scope pass types a bracket/case/
                      ;; union expression or its receiver instead of
                      ;; giving the operator a resolved exporter.
                      (and (memq head-name '(bracket case union))
                           (let ((ty (if (eq head-name 'case)
                                         (tl-aldor--expr-type-sefo
                                          abn (car args))
                                       (tl-aldor--expr-type-sefo abn node))))
                             (and ty (tl-aldor--resolve-type-alias abn ty))))))
           (owner-name (and owner (tl-aldor--sefo-head-name abn owner)))
           (head-ty (tl-aldor--expr-type-sefo abn head))
           (head-ty-name (and head-ty
                              (tl-aldor--sefo-head-name abn head-ty)))
           (head-resolved-ty (tl-aldor--resolve-type-alias abn head-ty))
           (head-resolved-name
            (tl-aldor--self-domain-name
             (and head-resolved-ty
                  (tl-aldor--sefo-head-name abn head-resolved-ty))))
           (head-param-name
            (and head-ty
                 (let ((pt (car (tl-aldor--fun-param-types abn head-ty))))
                   (and pt (tl-aldor--sefo-head-name abn pt)))))
           (value-apply
            (and head-id-p
                 head-ty
                 (not (eq head-ty-name '->))
                 (tl-aldor--domain-value-call-target head-ty-name
                                                     head-name)))
           (ptypes (and head-ty
                        (tl-aldor--fun-param-types abn head-ty)))
           (arg-types
            (mapcar (lambda (arg)
                      (let ((ty (tl-aldor--expr-type-sefo abn arg)))
                        (and ty (tl-aldor--type-node-key ty abn))))
                    args))
           (result-name
            (or (and expected (tl-aldor--sefo-head-name abn expected))
                (let ((ty (tl-aldor--expr-type-sefo abn node)))
                  (and ty (tl-aldor--sefo-head-name abn ty)))))
           (target (cond ((and head-id-p
                               (or (null head-ty)
                                   (eq head-ty-name '->))
                               (tl-aldor--op-target head (length args)
                                                    head-param-name
                                                    arg-types
                                                    result-name)))
                         ((or (tl-abn-node-p head 'Qualify)
                              (tl-aldor--member-selection-p head))
                          (tl-aldor--qualified-target
                           abn head (length args)))))
           (projection (tl-aldor--try-projection abn node env)))
        (cond
         ;; `D.op' used as a value selects the domain's operation.
         ((and (tl-aldor--member-selection-p node)
               (let ((selection-target
                      (tl-aldor--qualified-target abn node)))
                 (and selection-target
                      (setq target selection-target)
                      (setq args nil)
                      t)))
          target)
         ;; Applying a domain value, `r(args)': call the domain's
         ;; `apply' operation with the value as first argument.
         (value-apply
          (cons value-apply
                (cons (tl-aldor--lower-expr abn head env)
                      (mapcar (lambda (arg)
                                (tl-aldor--lower-expr abn arg env))
                              args))))
         ;; A domain or category operation: call the instance's own
         ;; operation, chosen through the definition source position.
         (target
          (cons target
                (cl-loop for arg in args
                         for i from 0
                         for pt = (nth i ptypes)
                         collect
                         (if (and pt
                                  (eq (tl-aldor--sefo-head-name abn pt)
                                      'Generator))
                             (tl-aldor--lower-expr-gen abn arg env)
                           (tl-aldor--lower-expr abn arg env pt)))))
         ;; `op(args)$v' with V a value (a `with' parameter) is a
         ;; dynamic method of V's runtime type, not a statically known
         ;; domain operation, so it keeps its bare name.
         ((and (tl-abn-node-p head 'Qualify)
               (tl-abn-node-p (nth 2 head) 'Id)
               (assq (tl-abn-id-name (nth 2 head)) env)
               (tl-abn-node-p (nth 1 head) 'Id))
          (cons (tl-aldor--op-name (tl-abn-id-name (nth 1 head)))
                (mapcar (lambda (arg) (tl-aldor--lower-expr abn arg env))
                        args)))
         ;; `<<$String tr' reads the rest of the line as a String.
         ((and (tl-abn-node-p head 'Qualify)
               (= (length args) 1)
               (let ((b (nth 1 head)) (q (nth 2 head)))
                 (and (tl-abn-node-p b 'Id) (eq (tl-abn-id-name b) '<<)
                      (tl-abn-node-p q 'Id)
                      (eq (tl-abn-id-name q) 'String))))
          `(tl-read-line ,(tl-aldor--lower-expr abn (car args) env)))
         ;; Arithmetic on an exact domain (Fraction/Complex): use the
         ;; Calc-backed layer instead of the native operators.
         ((and head-id-p
               (tl-aldor--exact-op-target head-name owner-name))
          (cons (tl-aldor--exact-op-target head-name owner-name)
                (mapcar (lambda (a) (tl-aldor--lower-expr abn a env)) args)))
         ;; An overloaded reserved operator the program redefines:
         ;; choose the method vs the prelude operator by unifying the
         ;; operand type with each signature (type-driven, not by name).
         ((and head-id-p
               tl-aldor--reserved-def-params
               (memq head-name tl-aldor--reserved-fns)
               (gethash head-name tl-aldor--reserved-def-params))
          (let* ((idx (tl-aldor--overload-operand-index head-name))
                 (operand (nth idx args))
                 (opnd-sefo (and operand (tl-aldor--expr-type-sefo abn operand)))
                 (opnd-head (and opnd-sefo
                                 (tl-aldor--sefo-head-name abn opnd-sefo)))
                 (opnd-ty (or (and opnd-sefo
                                  (tl-aldor--sefo-to-type abn opnd-sefo))
                              ;; Literals have no annotated sefo, but their
                              ;; default domain decides between a program's
                              ;; overload and the prelude output operation.
                              (cond ((tl-abn-node-p operand 'LitString)
                                     (tl-tcon 'String nil))
                                    ((tl-abn-node-p operand 'LitInteger)
                                     (tl-tcon 'Integer nil))
                                    ((tl-abn-node-p operand 'LitFloat)
                                     (tl-tcon 'Float nil))
                                    ((tl-abn-node-p operand 'LitChar)
                                     (tl-tcon 'Character nil)))))
                 ;; A Character operand (notably `newline') prints as a
                 ;; character, whether or not its syme is resolved.
                 (char-p (and (eq head-name '<<)
                              (or (eq opnd-head 'Character)
                                  (eq (and operand
                                           (tl-aldor--lower-expr abn operand env))
                                      'tl-newline))))
                 (prog-cands (mapcar (lambda (ps) (cons 'program (nth idx ps)))
                                     (gethash head-name
                                              tl-aldor--reserved-def-params)))
                 (prel (tl-aldor--prelude-overload-scheme head-name))
                 (res (and opnd-ty prel
                           (tl-resolve-overload-params
                            opnd-ty
                            (append prog-cands
                                    (list (cons 'prelude
                                                (tl-scheme-nth-param prel idx))))))))
            (cons (cond
                   ((eq res 'program)
                    (or (tl-aldor--mangled-def head) head-name))
                   (char-p 'tl-output-char)
                   (res (tl-aldor--prelude-overload-target head-name))
                   (t
                    ;; Unresolved (missing type info): keep the existing
                    ;; source-position-based decision.
                    (tl-aldor--lower-expr abn head env)))
                  (mapcar (lambda (a) (tl-aldor--lower-expr abn a env)) args))))
         ;; A prelude type application used as a value, e.g. `List I'.
         ((and head-id-p (tl-aldor--domain-id-p head))
          `(quote ,(tl-aldor--type-data abn node)))
        ;; Record construction: bracket exported by a Record type.
        ((and (eq head-name 'bracket) (eq owner-name 'Record))
        (cons 'Record
              (mapcar (lambda (arg) (tl-aldor--lower-expr abn arg env))
                      args)))
       ;; Union construction: bracket exported by a Union type.  The
       ;; branch tag identifies which component the value belongs to.
       ((and (eq head-name 'bracket) (eq owner-name 'Union))
        (let* ((declares (tl-aldor--sefo-declares owner))
               (idx (or (and head-syme
                             (tl-abn-syme-original abn head-syme)
                             (tl-aldor--decl-index
                              abn declares
                              (tl-aldor--union-bracket-tag
                               abn head-syme owner)))
                        (tl-aldor--union-payload-index
                         abn declares (car args)))))
          (unless idx
            (signal 'termlisp-aldor-error '("union branch not in type")))
          (unless (= (length args) 1)
            (signal 'termlisp-aldor-error
                    '("union construction expects one argument")))
          `(Union ,idx ,(tl-aldor--lower-expr abn (car args) env))))
        ;; union v: wrap the payload in the branch picked by its
        ;; static type; the tag is inferred by the compiler.
        ((eq head-name 'union)
         (unless (= (length args) 1)
           (signal 'termlisp-aldor-error
                   '("union expects one argument")))
         (let* ((owner (or (and head-syme
                                (tl-aldor--syme-owner-sefo abn head-syme))
                           (let ((ty (tl-aldor--expr-type-sefo abn node)))
                             (and ty (tl-aldor--resolve-type-alias abn ty)))
                           (tl-aldor--union-owner-sefo abn)))
                (declares (and owner (tl-aldor--sefo-declares owner)))
                (idx (or (tl-aldor--arrow-branch-index
                          abn head-syme declares)
                         (and declares
                              (tl-aldor--union-payload-index
                               abn declares (car args))))))
           (unless (and owner idx)
             (signal 'termlisp-aldor-error
                     '("union without an identifiable branch")))
           `(Union ,idx ,(tl-aldor--lower-expr abn (car args) env))))
        ;; [a, b, c] parses as bracket(a, b, c): fold into Cons chains.
        ;; A single comprehension argument is already the list.
        ((eq head-name 'bracket)
         (cond
          ;; A single comprehension argument is already the list.
          ((and (= (length args) 1)
                (tl-abn-node-p (car args) 'Collect))
           (tl-aldor--lower-expr abn (car args) env))
          ;; `[g]' over a generator is that generator's elements,
          ;; collected, not a one-element list.
          ((and (= (length args) 1)
                (eq (tl-aldor--sefo-head-name
                     abn (tl-aldor--expr-type-sefo abn (car args)))
                    'Generator))
           (tl-aldor--lower-generator-to-list abn (car args) env))
          (t
           (let ((form 'Nil))
             (dolist (arg (reverse args))
               (setq form (list 'Cons
                                (tl-aldor--lower-expr abn arg env)
                                form)))
             form))))
        ;; Union case test: case(u, tag).
        ((eq head-name 'case)
         (unless (and (eq owner-name 'Union) (= (length args) 2))
           (signal 'termlisp-aldor-error
                   '("case is only supported on unions")))
         (let* ((tag-arg (cadr args))
                ;; The branch tag may legitimately be named `nil',
                ;; so presence is decided by the name cell, not by
                ;; the name itself.
                (tag-cell (and (tl-abn-node-p tag-arg 'Id)
                               (tl-abn-id-name-cell tag-arg)))
                (idx (and tag-cell
                          (tl-aldor--decl-index
                           abn (tl-aldor--sefo-declares owner)
                           (cdr tag-cell)))))
           (unless idx
             (signal 'termlisp-aldor-error
                     (list (format "No union branch |%s|"
                                   (and tag-cell (cdr tag-cell))))))
           `(UnionCase ,(tl-aldor--lower-expr abn (car args) env) ,idx)))
       ;; Record/Union field projection: recv.tag.
       (projection)
        ;; Unary minus: -x.
        ((and (eq head-name '-) (= (length args) 1))
         (list '- (tl-aldor--lower-expr abn (car args) env)))
        ;; String constructor: new(n) is n spaces.
        ((and (eq head-name 'new) (= (length args) 1)
              (eq (tl-aldor--sefo-head-name
                   abn (tl-aldor--expr-type-sefo abn node))
                  'String))
         `(tl-new-string ,(tl-aldor--lower-expr abn (car args) env)
                         tl-space))
        ;; Array/String constructor: new(n, fill).
        ((and (eq head-name 'new) (= (length args) 2))
         (if (eq (tl-aldor--sefo-head-name
                  abn (tl-aldor--expr-type-sefo abn node))
                 'String)
             `(tl-new-string ,(tl-aldor--lower-expr abn (car args) env)
                             ,(tl-aldor--lower-expr abn (cadr args) env))
           `(NewArray ,(tl-aldor--lower-expr abn (car args) env)
                      ,(tl-aldor--lower-expr abn (cadr args) env))))
        ;; Array element read: arr(i).  The receiver may itself be
        ;; an application (`a(i)(j)'), so array-ness is taken from
        ;; the head expression's type; Array indexes are shifted to
        ;; the zero-based Lisp vector.
        ((and (= (length args) 1)
              (memq head-resolved-name
                    '(PrimitiveArray PackedPrimitiveArray ArrayType Array Vector String)))
         `(ArrayRef ,(tl-aldor--lower-expr abn head env)
                    ,(tl-aldor--array-index-ir
                      head-resolved-name
                      (tl-aldor--lower-expr abn (car args) env))))
        ;; Applying a function to a tuple expands it into the
        ;; function's argument list: `f (a, b, c)'.
        ((and (= (length args) 1)
              (tl-aldor--tuple-valued-p abn (car args)))
         `(ApplyTuple ,(tl-aldor--lower-expr abn head env)
                      ,(tl-aldor--lower-expr abn (car args) env)))
         ;; Unary `<< x' formats x as a String.
         ((and (eq head-name '<<) (= (length args) 1)
               (eq (tl-aldor--lower-id head env) 'tl-output-<<))
          `(tl-format ,(tl-aldor--lower-expr abn (car args) env)))
         ;; Prelude output: a Character operand prints as a character
         ;; (so `<< newline' emits a newline), everything else as text.
         ((and (eq head-name '<<) (= (length args) 2)
               (eq (tl-aldor--lower-id head env) 'tl-output-<<))
          (let* ((opnd (cadr args))
                 (ty (tl-aldor--sefo-head-name
                      abn (tl-aldor--expr-type-sefo abn opnd)))
                 (w (tl-aldor--lower-expr abn (car args) env))
                 (v (tl-aldor--lower-expr abn opnd env)))
            ;; A Character operand prints as a character; `newline' is
            ;; such a value even when its syme is not resolved.
            (if (or (eq ty 'Character) (eq v 'tl-newline))
                `(tl-output-char ,w ,v)
              `(tl-output-<< ,w ,v))))
         (t
          (if (and head-id-p
                   (assoc (symbol-name head-name) tl-aldor--ops)
                   (not (memq head-name tl-aldor--user-functions)))
              ;; A prelude operator the visible domains do not supply at
              ;; this arity: use the prelude implementation rather than
              ;; the head's (single-overload) domain operation.
              (cons (cdr (assoc (symbol-name head-name) tl-aldor--ops))
                    (mapcar (lambda (a) (tl-aldor--lower-expr abn a env))
                            args))
            (let* ((operand-target
                    (and head-id-p
                         (tl-aldor--operand-op-target
                          abn args head-name (length args)))))
              (cons (or operand-target
                        (if head-id-p
                            (tl-aldor--lower-id head env (length args))
                          (tl-aldor--lower-expr abn head env)))
                    (cl-loop for arg in args
                             for i from 0
                             for pt = (nth i ptypes)
                             collect
                             (if (and pt
                                      (eq (tl-aldor--sefo-head-name abn pt)
                                          'Generator))
                                 (tl-aldor--lower-expr-gen abn arg env)
                               (tl-aldor--lower-expr abn arg env pt)))))))))))

(defun tl-aldor--lower-lambda (abn lambda env)
  "Lower expression LAMBDA given environment ENV."
  (let* ((params (nth 1 lambda))
         (body (car (last (cdr lambda))))
         (names (tl-aldor--param-names params))
         (pre (cl-remove-if
               (lambda (n)
                 (or (memq n names)
                     (assq n tl-aldor--domain-vars)))
               (delete-dups (tl-aldor--expr-assign-names body))))
         (env1 (append (mapcar (lambda (n) (cons n n)) names)
                       (mapcar (lambda (n) (cons n n)) pre)
                       env)))
    `(lambda (,@names)
       ,(tl-aldor--prebind-let
         pre
         (tl-aldor--wrap-return
          body
          (tl-aldor--lower-expr abn body env1))))))

(defun tl-aldor--lower-where (abn node env)
  "Lower Where NODE given environment ENV.
Every child but the last is a local define; the last child is the
expression.  The defines become let bindings in source order, so a
later define may call an earlier one, and the expression lowers with
the names in scope.  A `where { ... }' block contributes its defines in
order."
  (let* ((kids (cdr node))
         (body (car (last kids)))
         (env1 env)
         (binds nil))
    (cl-labels
        ((add (def)
           (unless (tl-abn-node-p def 'Define)
             (signal 'termlisp-aldor-error
                     (list (format "Unsupported where element |%s|"
                                   (car-safe def)))))
           (let ((decl (nth 1 def))
                 (value (nth 2 def)))
             (cond
              ;; A local type alias is compile-time only.
              ((tl-abn-node-p decl 'Id) nil)
              ((not (tl-abn-node-p decl 'Declare))
               (signal 'termlisp-aldor-error
                       '("where define without declaration")))
              (t
               (let ((name (tl-aldor--decl-name decl)))
                 (push (list name
                             (if (tl-abn-node-p value 'Lambda)
                                 (tl-aldor--lower-lambda abn value env1)
                               (tl-aldor--lower-expr abn value env1)))
                       binds)
                 (setq env1 (cons (cons name name) env1))))))))
      (dolist (def (butlast kids))
        (if (tl-abn-node-p def 'Sequence)
            (mapc #'add (cdr def))
          (add def))))
    `(Let ,(nreverse binds)
          ,(tl-aldor--lower-expr abn body env1))))

;;; Loop support.
;;;
;;; A `Repeat' breaks the substitution model: its body runs many
;;; times, so locals assigned inside must become real variables.
;;; Lowering scans the raw body for assignment targets already bound,
;;; closes that set over value dependencies, and binds the entry
;;; values in a Let that covers the loop and the rest of the
;;; sequence.  Inside the loop those names read and write the
;;; variable; the loop machinery itself (iterator variable, segment
;;; bounds, list walk) is bound by a second Let inside the core.
;;; Break and iterate compile to throws caught by fixed tags; the
;;; innermost catch of a nested loop wins.

(defvar tl-aldor--loop-depth 0
  "Number of Repeat nodes currently being lowered.
Break and iterate are only valid while this is positive.")

(defvar tl-aldor--goto-region nil
  "Non-nil while lowering a labeled region (a sequence with gotos.
Names the region assigns are pre-bound as variables at the region top,
and nested sequences must not re-enter labeled lowering.")

(defun tl-aldor--goto-prebind-names (node)
  "Return the names a labeled (goto) region around NODE must pre-bind.
Jumps skip and repeat statements, so substitution bindings would read
stale values; every name the region introduces becomes a top-level
variable instead.  Nested lambdas keep their own scope."
  (let ((names nil))
    (cl-labels ((add (n) (when (and n (symbolp n)) (push n names)))
                (walk (n)
                  (when (consp n)
                    (cond
                     ((eq (car n) 'Lambda) nil)
                     ((eq (car n) 'Sequence)
                      (dolist (c (cdr n)) (walk c)))
                     ((eq (car n) 'Local)
                      (let ((inner (nth 1 n)))
                        (when (tl-abn-node-p inner 'Declare)
                          (let ((name-node (nth 1 inner)))
                            (if (tl-abn-node-p name-node 'Comma)
                                (dolist (id (cdr name-node))
                                  (when (tl-abn-node-p id 'Id)
                                    (add (tl-abn-id-name id))))
                              (when (tl-abn-node-p name-node 'Id)
                                (add (tl-abn-id-name name-node))))))
                        (walk inner)))
                     ((and (eq (car n) 'Assign)
                           (tl-abn-node-p (nth 1 n) 'Id))
                      (add (tl-abn-id-name (nth 1 n)))
                      (walk (nth 2 n)))
                     ((and (eq (car n) 'Assign)
                           (tl-abn-node-p (nth 1 n) 'Declare))
                      (add (tl-aldor--decl-name (nth 1 n)))
                      (walk (nth 2 n)))
                     ((eq (car n) 'Declare) nil)
                     (t (walk (car n))
                        (when (consp (cdr n))
                          (walk (cdr n))))))))
      (walk node))
    (delete-dups (nreverse names))))

(defun tl-aldor--split-labels (elems)
  "Split ELEMS into labeled segments ((BOUND . SEG-ELEMS) ...).
BOUND is the label that starts the segment: `start' for elements
leading before any Label, then each Label's name.  The Label
elements themselves are consumed as boundaries."
  (let ((segs nil)
        (cur nil)
        (bound 'start))
    (dolist (e elems)
      (if (tl-abn-node-p e 'Label)
          (let ((name (and (tl-abn-node-p (nth 1 e) 'Id)
                           (tl-abn-id-name (nth 1 e)))))
            (unless name
              (signal 'termlisp-aldor-error '("label without a name")))
            (push (cons bound (nreverse cur)) segs)
            (setq bound name
                  cur nil)
            ;; The labeled statement opens the new segment.
            (when (nth 2 e)
              (push (nth 2 e) cur)))
        (push e cur)))
    (push (cons bound (nreverse cur)) segs)
    (nreverse segs)))

(defun tl-aldor--lower-jump (kind)
  "Lower a break/iterate of KIND when inside a loop."
  (unless (> tl-aldor--loop-depth 0)
    (signal 'termlisp-aldor-error
            (list (format "%s outside of a loop"
                          (if (eq kind 'Break) "break" "iterate")))))
  (list kind))

(defconst tl-aldor--stable-ops
  '(+
    - * / quo mod ^ gcd min max
    = ~= < <= > >= and or not
    cons first rest empty? nil?
    ListFirst ListRest ListEmpty
    zero? even? odd?
    char substring concat rightTrim length)
  "Operators whose application is a stable (pure, immutable) value.
Substituting such an expression at each use is sound.  Constructors that
allocate mutable objects (`bracket', `new', `Record', `Union') are NOT
stable: each evaluation must be bound once so aliases share the object.")

(defconst tl-aldor--value-type-heads
  '(AldorInteger Integer SingleInteger MachineInteger DoubleFloat Float
    Boolean Character String List Generator Unit ->)
  "Type head names whose values are immutable (safe to substitute).
Anything else -- Record, Union, Array, File, a domain -- is a handle.")

(defun tl-aldor--handle-type-head-p (head)
  "Non-nil when type-head name HEAD denotes a mutable/handle type."
  (and head (not (memq head tl-aldor--value-type-heads))))

(defun tl-aldor--stable-rhs-p (node)
  "Non-nil when re-evaluating NODE is observationally equivalent.
A literal, identifier, lambda, or tuple of stable values is stable, as
is a pure operator applied to stable arguments.  Calls to user-defined
or effectful functions, allocation (`new'), generators and comprehensions
are not: they may allocate, mutate, or have effects, so their result must
be bound to a variable exactly once rather than substituted."
  (cond
   ((tl-abn-node-p node 'Id) t)
   ((tl-abn-node-p node 'LitInteger) t)
   ((tl-abn-node-p node 'LitFloat) t)
   ((tl-abn-node-p node 'LitString) t)
   ((tl-abn-node-p node 'LitChar) t)
   ((tl-abn-node-p node 'Lambda) t)
   ((tl-abn-node-p node 'Comma)
    (cl-every #'tl-aldor--stable-rhs-p (cdr node)))
   ((tl-abn-node-p node 'Apply)
    (let ((h (nth 1 node)))
      (and (tl-abn-node-p h 'Id)
           (memq (tl-abn-id-name h) tl-aldor--stable-ops)
           (cl-every #'tl-aldor--stable-rhs-p (cddr node)))))
   (t nil)))

(defun tl-aldor--contains (node tag)
  "Return non-nil when raw ABN NODE contains a node headed by TAG.
Dotted annotation pairs inside the tree are traversed safely."
  (cond ((not (consp node)) nil)
        ((eq (car node) tag) t)
        (t (or (tl-aldor--contains (car node) tag)
               (and (consp (cdr node))
                    (tl-aldor--contains (cdr node) tag))))))

(defun tl-aldor--assigned-names (node)
  "Return the names assigned by raw ABN NODE, left to right.
Lambda bodies are not traversed."
  (let (names)
    (cl-labels
        ((walk (x)
           (when (consp x)
             (cond
              ((eq (car x) 'Lambda) nil)
              ((eq (car x) 'Assign)
               (let ((lhs (nth 1 x)))
                 (cond
                  ((tl-abn-node-p lhs 'Id)
                   (let ((name (tl-abn-id-name lhs)))
                     (when name (push name names))))
                  ;; r.tag := v mutates the receiver too.
                  ((tl-abn-node-p lhs 'Apply)
                   (let ((recv (nth 1 lhs)))
                     (when (tl-abn-node-p recv 'Id)
                       (let ((name (tl-abn-id-name recv)))
                         (when name (push name names))))))))
                (walk (nth 1 x))
                (walk (nth 2 x)))
              ;; A `for v in ...' reuses an existing V, so it counts as
              ;; an assignment to it.
              ((eq (car x) 'For)
               (let ((name (tl-aldor--iter-name (nth 1 x))))
                 (when name (push name names)))
               (walk (nth 2 x))
               (walk (nth 3 x)))
              (t (let ((rest x))
                   (while (consp rest)
                     (walk (car rest))
                     (setq rest (cdr rest)))))))))
      (walk node))
    (nreverse names)))

(defun tl-aldor--refs-p (form names)
  "Return non-nil when FORM mentions one of NAMES as a variable.
Quoted data and function cells are not variable references, and
lambda parameters shadow the names they bind."
  (cond ((symbolp form) (memq form names))
        ((not (consp form)) nil)
        ((memq (car form) '(quote function)) nil)
        ((and (eq (car form) 'lambda) (listp (nth 1 form)))
         (tl-aldor--refs-p (cddr form)
                           (cl-remove-if (lambda (n) (memq n (nth 1 form)))
                                         names)))
        (t (or (tl-aldor--refs-p (car form) names)
               (tl-aldor--refs-p (cdr form) names)))))

(defun tl-aldor--promotion-closure (frame mutable)
  "Extend MUTABLE with FRAME entries whose values mention it.
A substitution value that reads a mutated name would otherwise
observe later updates, so such entries must be captured (rebound to
their entry value) together with the mutated names."
  (let ((result mutable) (changed t))
    (while changed
      (setq changed nil)
      (dolist (entry frame)
        (when (and (consp entry)
                   (not (memq (car entry) result))
                   (tl-aldor--refs-p (cdr entry) result))
          (push (car entry) result)
          (setq changed t))))
    result))

(defun tl-aldor--prepare-repeat (abn node frame locals)
  "Promote mutated locals and lower Repeat NODE.
Return a list (FRAME1 LOCALS1 BINDS CORE) where FRAME1 maps every
promoted name to itself, LOCALS1 extends the assignable names, BINDS
are the Let bindings capturing entry values, and CORE is the lowered
loop."
  (let* ((mutable (delete-dups
                   (tl-aldor--promotion-closure
                    frame (tl-aldor--assigned-names node))))
         (binds (mapcar (lambda (m) (list m (cdr (assq m frame)))) mutable))
         (frame1 (append (mapcar (lambda (m) (cons m m)) mutable)
                         (cl-remove-if (lambda (e) (memq (car e) mutable))
                                       frame)))
         (locals1 (append mutable locals))
         (core (tl-aldor--lower-repeat abn node frame1 locals1)))
    (list frame1 locals1 binds core)))

(defun tl-aldor--lower-expr-repeat (abn node frame)
  "Lower standalone Repeat NODE with no continuation expression."
  (pcase-let ((`(,_frame ,_locals ,binds ,core)
               (tl-aldor--prepare-repeat abn node frame nil)))
    (if binds `(Let ,binds ,core) core)))

(defvar tl-aldor--gen-blocks nil
  "Accumulator of (LABEL . CODE) states while flattening a generator.")

(defun tl-aldor--gen-vars (ir acc)
  "Collect variable names bound inside IR into ACC."
  (cond
   ((not (consp ir)) acc)
   ((memq (car ir) '(quote function)) acc)
   ((eq (car ir) 'Let)
    (dolist (b (nth 1 ir))
      (unless (memq (car b) acc) (push (car b) acc))
      (setq acc (tl-aldor--gen-vars (cadr b) acc)))
    (dolist (e (cddr ir)) (setq acc (tl-aldor--gen-vars e acc)))
    acc)
   ((eq (car ir) 'Setq)
    (unless (memq (nth 1 ir) acc) (push (nth 1 ir) acc))
    (tl-aldor--gen-vars (nth 2 ir) acc))
   (t (dolist (e (cdr ir)) (setq acc (tl-aldor--gen-vars e acc)))
      acc)))

(defun tl-aldor--gen-advance (k)
  "IR to jump to state K through the dispatch loop."
  `(Seq (Setq %pc (quote ,k)) (Throw tl-seq-next nil)))

(defun tl-aldor--gen-block (code)
  "Record a state running CODE and return its label."
  (let ((l (tl-aldor--gen-fresh "%gl")))
    (push (cons l code) tl-aldor--gen-blocks)
    l))

(defun tl-aldor--gen-seq (forms k)
  "Flatten FORMS so control continues at state K; return entry label."
  (if (null forms)
      k
    (tl-aldor--gen-flat (car forms) (tl-aldor--gen-seq (cdr forms) k))))

(defun tl-aldor--gen-flat (ir k)
  "Flatten IR into states, continuing at K; return the entry label.
Loops, conditionals and `Yield' become labelled states so a `yield'
can suspend and later resume at the right point."
  (pcase (car-safe ir)
    ('nil k)
    ('Seq (tl-aldor--gen-seq (cdr ir) k))
    ('Let
     (let ((setqs (mapcar (lambda (b) (list 'Setq (car b) (cadr b)))
                          (nth 1 ir))))
       (tl-aldor--gen-seq (append setqs (cddr ir)) k)))
    ('While
     (let* ((lstart (tl-aldor--gen-fresh "%gl"))
            (entry (tl-aldor--gen-seq (cddr ir) lstart)))
       (push (cons lstart
                   `(if ,(nth 1 ir)
                        ,(tl-aldor--gen-advance entry)
                      ,(tl-aldor--gen-advance k)))
             tl-aldor--gen-blocks)
       lstart))
    ('if
     (let* ((lt (tl-aldor--gen-flat (nth 2 ir) k))
            (le (tl-aldor--gen-flat (nth 3 ir) k))
            (l (tl-aldor--gen-fresh "%gl")))
       (push (cons l
                   `(if ,(nth 1 ir)
                        ,(tl-aldor--gen-advance lt)
                      ,(tl-aldor--gen-advance le)))
             tl-aldor--gen-blocks)
       l))
    ('Yield
     (tl-aldor--gen-block
      `(Seq (Setq %pc (quote ,k)) (Throw tl-gen-yield ,(nth 1 ir)))))
    (_
     (tl-aldor--gen-block `(Seq ,ir ,(tl-aldor--gen-advance k))))))

(defun tl-aldor--gen-peel-lets (ir binds)
  "Peel a leading Let chain from IR, returning (BINDS . REST).
The bindings initialize once when the generator is created."
  (if (and (consp ir) (eq (car ir) 'Let))
      (let ((body (cddr ir)))
        (tl-aldor--gen-peel-lets
         (if (cdr body) (cons 'Seq body) (car body))
         (append binds (nth 1 ir))))
    (list binds ir)))

(defun tl-aldor--lower-expr-gen (abn node env)
  "Lower NODE in a position where a Generator value is expected.
A comprehension `e for v in g' is a Generator here, not a list."
  (if (tl-abn-node-p node 'Collect)
      (let ((tl-aldor--collect-as-generator t))
        (tl-aldor--lower-expr abn node env))
    (tl-aldor--lower-expr abn node env)))

(defun tl-aldor--ir-to-generator (core)
  "Wrap resumable body IR CORE in a state-machine generator closure."
  (let* ((peel (tl-aldor--gen-peel-lets core nil))
         (binds (car peel))
         (rest (cadr peel))
         (vars (cl-remove-if (lambda (v) (assq v binds))
                             (tl-aldor--gen-vars rest nil)))
         (tl-aldor--gen-blocks nil)
         (entry (tl-aldor--gen-flat rest 'done))
         (chain nil))
    (push (cons 'done '(Throw tl-gen-done (quote tl-gen-done)))
          tl-aldor--gen-blocks)
    (setq chain '(error "invalid generator state"))
    (dolist (b tl-aldor--gen-blocks)
      (setq chain `(if (eq %pc (quote ,(car b))) ,(cdr b) ,chain)))
    `(Let ((%pc (quote ,entry))
           ,@binds
           ,@(mapcar (lambda (v) (list v nil)) vars))
       (lambda ()
         (Catch tl-gen-yield
           (Catch tl-gen-done
             (While True
               (Catch tl-seq-next
                 ,chain))))))))

(defun tl-aldor--lower-generate-lazy (abn body env)
  "Lower Generate BODY to a resumable state-machine closure."
  (let* ((tl-aldor--generating t)
         (core (if (tl-abn-node-p body 'Repeat)
                   (tl-aldor--lower-expr-repeat abn body env)
                 (tl-aldor--lower-expr abn body env))))
    (tl-aldor--ir-to-generator core)))

(defun tl-aldor--lower-generate (abn expr env)
  "Lower Generate NODE to a generator value.
The value is a zero-argument closure; each call resumes the body and
returns the next yielded value, or the symbol `tl-gen-done' when the
body finishes.  Bodies with break/iterate/goto keep the eager list
lowering, which cannot suspend."
  (let ((body (if (nth 2 expr) (nth 2 expr) (nth 1 expr))))
    (if (or (tl-aldor--contains body 'Break)
            (tl-aldor--contains body 'Iterate)
            (tl-aldor--contains body 'Goto))
        (let* ((tl-aldor--yield-var '%yield)
               (core (if (tl-abn-node-p body 'Repeat)
                         (tl-aldor--lower-expr-repeat abn body env)
                       (tl-aldor--lower-expr abn body env))))
          `(Let ((%yield Nil)) ,core ,(tl-aldor--ir-reverse '%yield)))
      (tl-aldor--lower-generate-lazy abn body env))))

(defun tl-aldor--iter-name (lhs)
  "Return the variable name of a for-loop target LHS, or nil."
  (let ((l (if (tl-abn-node-p lhs 'Free) (nth 1 lhs) lhs)))
    (and (tl-abn-node-p l 'Id) (tl-abn-id-name l))))

(defun tl-aldor--iter-parts (abn iter frame)
  "Return (VAR LETBINDS PRE BIND COND STEP) for one lockstep loop ITER.
LETBINDS bind fresh names before the loop; PRE runs once before the
loop (assigning an already-promoted loop variable); BIND runs each
iteration.  COND advances a pull-based generator and tests for
exhaustion.  Returns nil when ITER is unsupported."
  (cond
   ((eq (car iter) 'While)
    (let* ((cond-node (nth 1 iter))
           (condition (if (tl-abn-node-p cond-node 'Test)
                          (nth 1 cond-node)
                        cond-node)))
      (list nil nil nil nil (tl-aldor--lower-expr abn condition frame) nil nil)))
   ((eq (car iter) 'For)
    (let ((var (tl-aldor--iter-name (nth 1 iter)))
          (gen (nth 2 iter)))
      (when var
        (let* ((promoted (and (assq var frame)
                              (eq (cdr (assq var frame)) var)))
               (segment (tl-aldor--segment-of gen)))
          (cond
           (segment
            (let* ((lo (tl-aldor--lower-expr abn (nth 0 segment) frame))
                   (hi-node (nth 1 segment))
                   (hi (and hi-node
                            (tl-aldor--lower-expr abn hi-node frame)))
                   (st (if (nth 2 segment)
                           (tl-aldor--lower-expr abn (nth 2 segment) frame)
                         1))
                   (hisym (tl-aldor--gen-fresh "%hi"))
                   (stsym (tl-aldor--gen-fresh "%st"))
                   (sgn (tl-aldor--gen-fresh "%sgn")))
              ;; The loop variable advances before each body run, so
              ;; it holds the last iterated value after the loop.  An
              ;; open segment (`lo.. by step') never ends on its own.
              (list var
                    (append (when hi (list (list hisym hi)))
                            (list (list stsym st)
                                  (list sgn `(if (< ,stsym 0) -1 1))
                                  (unless promoted
                                    (list var `(- ,lo ,st)))))
                    (when promoted (list `(Setq ,var (- ,lo ,st))))
                    `(Setq ,var (+ ,var ,stsym))
                    (if hi
                        `(<= (* ,sgn (- (+ ,var ,stsym) ,hisym)) 0)
                      'True)
                    nil
                    nil)))
           ((eq (tl-aldor--sefo-head-name
                 abn (tl-aldor--expr-type-sefo abn gen)) 'Generator)
            (let ((genv (tl-aldor--gen-fresh "%gen"))
                  (elt (tl-aldor--gen-fresh "%ge")))
              (list var
                    (list (list genv (tl-aldor--lower-expr-gen abn gen frame))
                          (list elt nil)
                          (unless promoted (list var nil)))
                    nil
                    `(Setq ,var ,elt)
                    `(Seq (Setq ,elt (funcall ,genv))
                          (not (eq ,elt (quote tl-gen-done))))
                    nil
                    nil)))
           (t
            (let ((walk (tl-aldor--gen-fresh "%walk")))
              (list var
                    (list (list walk (tl-aldor--lower-expr abn gen frame))
                          (unless promoted (list var nil)))
                    nil
                    `(Setq ,var (ListFirst ,walk))
                    `(not (ListEmpty ,walk))
                    `(Setq ,walk (ListRest ,walk))
                    nil))))))))))

(defun tl-aldor--lower-repeat (abn node frame locals)
  "Lower Repeat NODE given FRAME and LOCALS.
FRAME already maps every mutated name to its variable."
  (let* ((kids (cdr node))
         (body (car kids))
         (iters (cdr kids))
         (tl-aldor--loop-depth (1+ tl-aldor--loop-depth)))
    (unless body
      (signal 'termlisp-aldor-error '("repeat without a body")))
    (cond
     ;; repeat { ... } with no iterator: loop forever.
     ((null iters)
      (tl-aldor--wrap-break
       body
       `(While True
          ,(tl-aldor--wrap-iterate
            body
            (tl-aldor--lower-loop-body abn body frame locals)))))
     ;; Several iterators advance in lockstep: `for a in xs, b in ys'.
     ;; Pull-based iterators advance together, so an infinite inner
     ;; generator is bounded by a finite outer one.
      ((cdr iters)
       (let ((parts (mapcar (lambda (it)
                             (tl-aldor--iter-parts abn it frame))
                           iters)))
        (if (cl-every #'identity parts)
            (let* ((vars (delq nil (mapcar #'car parts)))
                   (frame1 (append (mapcar (lambda (v) (cons v v)) vars)
                                   frame))
                   (body-ir (tl-aldor--lower-loop-body abn body frame1 locals))
                   (body-ir (let ((acc body-ir))
                              (dolist (it iters acc)
                                (setq acc (tl-aldor--filter-wrap
                                           abn (nth 3 it) acc frame1)))))
                   (inits (delq nil (apply #'append
                                           (mapcar #'cadr parts))))
                   (pres (delq nil (apply #'append
                                          (mapcar (lambda (p) (nth 2 p)) parts))))
                   (binds (delq nil (mapcar (lambda (p) (nth 3 p)) parts)))
                   (conds (mapcar (lambda (p) (nth 4 p)) parts))
                   (steps (delq nil (mapcar (lambda (p) (nth 5 p)) parts)))
                   (posts (delq nil (apply #'append
                                           (mapcar (lambda (p) (nth 6 p)) parts))))
                   (loop `(While ,(if (cdr conds) (cons 'and conds) (car conds))
                             ,@binds
                             ,body-ir
                             ,@steps)))
               (tl-aldor--wrap-break
                body
                `(Let ,inits
                   ,(if (or pres posts)
                        (cons 'Seq (append pres (list loop) posts))
                      loop))))
           (tl-aldor--lower-repeat
           abn
           (cons 'Repeat
                 (cons (cons 'Repeat (cons body (cdr iters)))
                       (list (car iters))))
           frame locals))))
     (t
      (let ((iter (car iters)))
        (pcase (car iter)
          ('While
           (let* ((cond-node (nth 1 iter))
                  (condition (if (tl-abn-node-p cond-node 'Test)
                                 (nth 1 cond-node)
                               cond-node))
                  (test-ir (tl-aldor--lower-expr abn condition frame))
                  (body-ir (tl-aldor--wrap-iterate
                            body
                            (tl-aldor--lower-loop-body abn body
                                                       frame locals))))
             (tl-aldor--wrap-break body `(While ,test-ir ,body-ir))))
          ('For (tl-aldor--lower-for abn body iter frame locals))
          (_ (signal 'termlisp-aldor-error
                     (list (format "Unsupported loop iterator |%s|"
                                   (car iter)))))))))))

(defun tl-aldor--wrap-iterate (body-raw body-ir)
  "Wrap BODY-IR in an iterate catch when BODY-RAW contains iterate."
  (if (tl-aldor--contains body-raw 'Iterate)
      `(Catch tl-loop-next ,body-ir)
    body-ir))

(defun tl-aldor--wrap-break (body-raw loop-ir)
  "Wrap LOOP-IR in a break catch when BODY-RAW contains break."
  (if (tl-aldor--contains body-raw 'Break)
      `(Catch tl-loop-break ,loop-ir)
    loop-ir))

(defun tl-aldor--wrap-return (body-raw body-ir)
  "Wrap BODY-IR in a function-return catch when BODY-RAW contains return."
  (if (tl-aldor--contains body-raw 'Return)
      `(Catch tl-fn-return ,body-ir)
    body-ir))

(defun tl-aldor--lower-loop-body (abn body frame locals)
  "Lower loop BODY given FRAME and LOCALS as a sequence.
A single-statement body is wrapped in a Sequence first."
  (if (tl-abn-node-p body 'Sequence)
      (tl-aldor--lower-sequence abn body frame locals)
    (tl-aldor--lower-sequence abn (list 'Sequence body) frame locals)))

(defun tl-aldor--filter-wrap (abn filter body-ir frame)
  "Wrap BODY-IR in a filter test when FILTER (a raw Test) is present.
An absent filter is parsed as `Nothing', which contributes no test."
  (if (or (null filter) (tl-abn-node-p filter 'Nothing))
      body-ir
    (let ((condition (if (tl-abn-node-p filter 'Test)
                         (nth 1 filter)
                       filter)))
      `(if ,(tl-aldor--lower-expr abn condition frame) ,body-ir nil))))

(defun tl-aldor--segment-of (gen)
  "Return (LO HI STEP) for segment generator GEN, or nil.
STEP is the raw step expression, or nil for the default +1.  GEN is
raw ABN: `lo..hi' parses as Apply(`..', lo, hi) and `lo..hi by s' as
Apply(`by', seg, s)."
  (when (tl-abn-node-p gen 'Apply)
    (let* ((head (nth 1 gen))
           (head-name (and (tl-abn-node-p head 'Id) (tl-abn-id-name head))))
      (cond
       ((eq head-name '..)
        (when (and (nth 2 gen) (nth 3 gen))
          (list (nth 2 gen) (nth 3 gen) nil)))
       ((eq head-name 'by)
        (let* ((seg (nth 2 gen))
               (shead (nth 1 seg))
               (sname (and (tl-abn-node-p seg 'Apply)
                           (tl-abn-node-p shead 'Id)
                           (tl-abn-id-name shead))))
          (unless (eq sname '..)
            (signal 'termlisp-aldor-error
                    '("by without a segment generator")))
          ;; `lo.. by step' leaves the upper bound open; the loop runs
          ;; until a second generator or a break ends it.
          (unless (and (nth 2 seg) (nth 3 gen))
            (signal 'termlisp-aldor-error
                    '("malformed segment generator")))
          (list (nth 2 seg) (nth 3 seg) (nth 3 gen))))))))

(defun tl-aldor--lower-for (abn body iter frame locals)
  "Lower For ITER with loop BODY given FRAME and LOCALS."
  (let* ((lhs0 (nth 1 iter))
         ;; `for free i in ...' wraps the variable in a Free node.
         (lhs (if (tl-abn-node-p lhs0 'Free) (nth 1 lhs0) lhs0))
         (gen (nth 2 iter))
         (filter (nth 3 iter)))
    (unless (tl-abn-node-p lhs 'Id)
      (signal 'termlisp-aldor-error '("unsupported for-loop target")))
    (let ((var (tl-abn-id-name lhs))
          (segment (tl-aldor--segment-of gen)))
      (unless var
        (signal 'termlisp-aldor-error '("for-loop without a variable")))
      (if segment
          (tl-aldor--lower-for-segment abn body var segment filter
                                       frame locals)
        (tl-aldor--lower-for-list abn body var gen filter frame locals)))))

(defun tl-aldor--lower-for-segment (abn body var segment filter frame
                                        locals)
  "Lower an integer segment loop over SEGMENT (LO HI STEP-RAW).
The direction is taken from the step's runtime sign so that `by'
generators of either direction work; the default step is +1."
  (let* ((lo-ir (tl-aldor--lower-expr abn (nth 0 segment) frame))
         (hi-node (nth 1 segment))
         (hi-ir (and hi-node (tl-aldor--lower-expr abn hi-node frame)))
         (st-ir (if (nth 2 segment)
                    (tl-aldor--lower-expr abn (nth 2 segment) frame)
                  1))
         (frame1 (cons (cons var var) frame))
         (body-ir (tl-aldor--lower-loop-body abn body frame1 locals))
         (body-ir (tl-aldor--filter-wrap abn filter body-ir frame1))
         (body-ir (tl-aldor--wrap-iterate body body-ir))
         (while-form
          `(While ,(if hi-ir
                       `(<= (* %sgn (- ,var %hi)) 0)
                     'True)
             ,body-ir
             (Setq ,var (+ ,var %st)))))
    `(Let ((,var ,lo-ir)
           ,@(when hi-ir (list (list '%hi hi-ir)))
           (%st ,st-ir)
           (%sgn (if (< %st 0) -1 1)))
       ,(tl-aldor--wrap-break body while-form))))

(defun tl-aldor--list-walk-ops (abn gen)
  "Return (FIRST REST EMPTY) operation names for walking GEN.
A List-typed expression uses the internal always-inlined names; any
other expression keeps `first'/`rest'/`empty?', which the emitter
inlines over Cons data or leaves to the program's own definitions."
  (let ((head (tl-aldor--sefo-head-name
               abn (tl-aldor--expr-type-sefo abn gen))))
    (if (eq head 'List)
        '(ListFirst ListRest ListEmpty)
      '(first rest empty?))))

(defun tl-aldor--lower-for-list (abn body var gen filter frame locals)
  "Lower a generator loop: bind VAR to each element of GEN.
A Generator-typed GEN is pulled one element per iteration; anything
else is walked as a termlisp Cons list."
  (let* ((gen-head (tl-aldor--sefo-head-name
                    abn (tl-aldor--expr-type-sefo abn gen)))
         (gen-ir (tl-aldor--lower-expr-gen abn gen frame))
         (frame1 (cons (cons var var) frame))
         (body-ir (tl-aldor--lower-loop-body abn body frame1 locals))
         (body-ir (tl-aldor--filter-wrap abn filter body-ir frame1))
         (body-ir (tl-aldor--wrap-iterate body body-ir)))
    (cond
     ((eq gen-head 'String)
      (let ((strv (tl-aldor--gen-fresh "%str"))
            (idx (tl-aldor--gen-fresh "%gi")))
        `(Let ((,strv ,gen-ir) (,idx 0) (,var nil))
           ,(tl-aldor--wrap-break
             body
             `(While (< ,idx (length ,strv))
                (Setq ,var (aref ,strv ,idx))
                ,body-ir
                (Setq ,idx (1+ ,idx)))))))
     ((eq gen-head 'Generator)
      (let ((genv (tl-aldor--gen-fresh "%gen"))
            (elt (tl-aldor--gen-fresh "%ge")))
        `(Let ((,genv ,gen-ir) (,elt nil) (,var nil))
           ,(tl-aldor--wrap-break
             body
             `(While (Seq (Setq ,elt (funcall ,genv))
                          (not (eq ,elt (quote tl-gen-done))))
                (Setq ,var ,elt)
                ,body-ir)))))
     (t
      (let ((ops (tl-aldor--list-walk-ops abn gen)))
        `(Let ((%walk (tl-elements ,gen-ir)) (,var nil))
           ,(tl-aldor--wrap-break
             body
             `(While (not (,(nth 2 ops) %walk))
                (Setq ,var (,(nth 0 ops) %walk))
                ,body-ir
                (Setq %walk (,(nth 1 ops) %walk))))))))))

(defun tl-aldor--lower-generator-to-list (abn gen env)
  "Collect the generator GEN into a termlisp Cons list."
  (let ((genv (tl-aldor--gen-fresh "%gen"))
        (elt (tl-aldor--gen-fresh "%ge")))
    `(Let ((%collect Nil) (,genv ,(tl-aldor--lower-expr abn gen env))
           (,elt nil))
       (While (Seq (Setq ,elt (funcall ,genv))
                   (not (eq ,elt (quote tl-gen-done))))
         (Setq %collect (Cons ,elt %collect)))
       ,(tl-aldor--ir-reverse '%collect))))

(defun tl-aldor--ir-reverse (list-ir)
  "IR to reverse the tagged list LIST-IR, front-consing onto an accumulator."
  `(Let ((%rv Nil) (%rl ,list-ir))
        (While (not (ListEmpty %rl))
               (Setq %rv (Cons (ListFirst %rl) %rv))
               (Setq %rl (ListRest %rl)))
        %rv))

(defun tl-aldor--lower-collect (abn expr env)
  "Lower `[e for v in gen | filt]' (a Collect EXPR) to a list build.
The elements are produced in generator order."
  (let ((value (nth 1 expr))
        (for (nth 2 expr)))
    (unless (tl-abn-node-p for 'For)
      (signal 'termlisp-aldor-error
              '("collect without a for generator")))
    (let* ((lhs (nth 1 for))
           (gen (nth 2 for))
           (filter (nth 3 for))
           (var (and (tl-abn-node-p lhs 'Id) (tl-abn-id-name lhs))))
      (unless var
        (signal 'termlisp-aldor-error
                '("collect without a variable")))
      (let* ((frame1 (cons (cons var var) env))
             (value-ir (tl-aldor--lower-expr abn value frame1))
             (gen-p tl-aldor--collect-as-generator)
             (str-p (and (not gen-p)
                         (eq (tl-aldor--sefo-head-name
                              abn (tl-aldor--expr-type-sefo abn value))
                             'Character)))
             (step-ir (cond (gen-p `(Yield ,value-ir))
                            (str-p `(Setq %collect
                                          (concat %collect (string ,value-ir))))
                            (t `(Setq %collect (Cons ,value-ir %collect)))))
             (step-ir (tl-aldor--filter-wrap abn filter step-ir frame1))
             (segment (tl-aldor--segment-of gen))
             (loop
              (if segment
                  (let* ((lo-ir (tl-aldor--lower-expr abn (nth 0 segment) frame1))
                         (hi-node (nth 1 segment))
                         (hi-ir (and hi-node
                                     (tl-aldor--lower-expr abn hi-node frame1)))
                         (st-ir (if (nth 2 segment)
                                    (tl-aldor--lower-expr abn (nth 2 segment) frame1)
                                  1)))
                    `(Let ((,var ,lo-ir)
                           ,@(when hi-ir (list (list '%hi hi-ir)))
                           (%st ,st-ir)
                           (%sgn (if (< %st 0) -1 1)))
                       (While ,(if hi-ir
                                   `(<= (* %sgn (- ,var %hi)) 0)
                                 'True)
                         ,step-ir
                         (Setq ,var (+ ,var %st)))))
                (let* ((gen-ir (tl-aldor--lower-expr-gen abn gen frame1))
                       (gen-head (tl-aldor--sefo-head-name
                                  abn (tl-aldor--expr-type-sefo abn gen))))
                   (cond
                    ((eq gen-head 'String)
                     (let ((strv (tl-aldor--gen-fresh "%str"))
                           (idx (tl-aldor--gen-fresh "%gi")))
                       `(Let ((,strv ,gen-ir) (,idx 0) (,var nil))
                          (While (< ,idx (length ,strv))
                            (Setq ,var (aref ,strv ,idx))
                            ,step-ir
                            (Setq ,idx (1+ ,idx))))))
                    ((eq gen-head 'Generator)
                     (let ((genv (tl-aldor--gen-fresh "%gen"))
                           (elt (tl-aldor--gen-fresh "%ge")))
                       `(Let ((,genv ,gen-ir) (,elt nil) (,var nil))
                          (While (Seq (Setq ,elt (funcall ,genv))
                                      (not (eq ,elt (quote tl-gen-done))))
                            (Setq ,var ,elt)
                            ,step-ir))))
                    (t
                     (let ((ops (tl-aldor--list-walk-ops abn gen)))
                       `(Let ((%walk (tl-elements ,gen-ir)) (,var nil))
                          (While (not (,(nth 2 ops) %walk))
                            (Setq ,var (,(nth 0 ops) %walk))
                            ,step-ir
                            (Setq %walk (,(nth 1 ops) %walk)))))))))))
        (if gen-p
            (tl-aldor--ir-to-generator loop)
          `(Let ((%collect ,(if str-p "" 'Nil)))
             ,loop
             ,(if str-p '%collect (tl-aldor--ir-reverse '%collect))))))))

(defun tl-aldor--lower-sequence (abn node env &optional locals)
  "Lower |Sequence| NODE given environment ENV and LOCALS.
Elements are processed left to right.  Local declarations and
assignments are lowered by substitution: the environment maps each
local to its current lowered value.  An (Exit (Test COND) VALUE)
element -- Aldor's `cond => value' -- becomes a nested if, with the
remaining elements as the else branch.  A Repeat element promotes the
locals it mutates into variables (see `tl-aldor--prepare-repeat') and
wraps itself and the remaining elements in a Let; statement-position
If/break/iterate lower to a Seq so their effects run before the rest.
Assignment writes the variable of a parameter or loop-promoted local,
rebinds a substitution local, or introduces an implicit local, as in
Aldor.  Non-final elements outside the supported statement forms are
rejected."
  (let ((tl-aldor--import-env tl-aldor--import-env))
    (cl-labels
        ((lower (frame expr) (tl-aldor--lower-expr abn expr frame))
       (run (elems frame locals)
         (unless elems
           ;; `{}' is the unit value; a nested block can legitimately
           ;; end without an expression.
           (cl-return-from run nil))
         (let ((elem (car elems))
               (rest (cdr elems)))
           ;; A `free' declaration names shared domain state; its bare
           ;; form has no effect, and an initialized write goes to the
           ;; shared cell rather than a fresh local.
           (when (tl-abn-node-p elem 'Free)
             (let ((inner (nth 1 elem)))
               (cond
                ((memq (car-safe inner) '(Comma Declare Id))
                 (cl-return-from run (run rest frame locals)))
                ((and (tl-abn-node-p inner 'Assign)
                      (let* ((lhs (nth 1 inner))
                             (name (if (tl-abn-node-p lhs 'Declare)
                                       (tl-aldor--decl-name lhs)
                                     (and (tl-abn-node-p lhs 'Id)
                                          (tl-abn-id-name lhs)))))
                        (and name (assq name tl-aldor--domain-vars))))
                 (let* ((lhs (nth 1 inner))
                        (name (if (tl-abn-node-p lhs 'Declare)
                                  (tl-aldor--decl-name lhs)
                                (tl-abn-id-name lhs)))
                        (cell (cdr (assq name tl-aldor--domain-vars)))
                        (rhs (lower frame (nth 2 inner))))
                   (cl-return-from run
                     (if rest
                         `(Seq (FieldSet ,cell 0 ,rhs)
                               ,(run rest frame locals))
                       `(FieldSet ,cell 0 ,rhs))))))))
           ;; Wrappers that carry no semantics of their own.
           (while (and (consp elem)
                       (memq (car elem)
                             '(Paren Do Documented Hide Fix Builtin
                               Default DDefine Free Fluid Nothing)))
             (setq elem (nth 1 elem)))
           (cond
             ((tl-abn-node-p elem 'Local)
              (let ((inner (nth 1 elem)))
                (cond
                 ;; `local m: T;' -- a bare declaration introduces a
                 ;; real variable covering the rest of the sequence.
                  ((tl-abn-node-p inner 'Declare)
                   (if tl-aldor--goto-region
                       ;; Pre-bound at the region top: a jump may skip
                       ;; this declaration entirely.
                       (run rest frame locals)
                     (let ((name-node (nth 1 inner)))
                       (if (tl-abn-node-p name-node 'Comma)
                         ;; `local a, b: T;' -- every comma name gets a
                         ;; variable covering the rest of the sequence.
                         (let ((names (mapcar #'tl-abn-id-name
                                              (cdr name-node))))
                           (when (memq nil names)
                             (signal 'termlisp-aldor-error
                                     '("Local without a name")))
                           (when rest
                             `(Let ,(mapcar (lambda (n) (list n nil)) names)
                                ,(run rest
                                      (append (mapcar (lambda (n)
                                                        (cons n n))
                                                      names)
                                              frame)
                                      (append names locals)))))
                       (let ((name (tl-abn-id-name name-node)))
                         (unless name
                           (signal 'termlisp-aldor-error
                                   (list (format "Local without a name: %S"
                                                 inner))))
                          (when rest
                            `(Let ((,name nil))
                               ,(run rest (cons (cons name name) frame)
                                     (cons name locals)))))))))
                  ((not (tl-abn-node-p inner 'Assign))
                  (signal 'termlisp-aldor-error
                          (list (format "Malformed local: %S" inner))))
                  (t
                   (let ((assign inner))
                 (let ((decl (nth 1 assign)))
                   (unless (tl-abn-node-p decl 'Declare)
                     (signal 'termlisp-aldor-error
                             (list (format "Local without declaration: %S"
                                           decl))))
                   (let ((name (tl-abn-id-name (nth 1 decl))))
                     (unless name
                       (signal 'termlisp-aldor-error
                               (list (format "Local without a name: %S"
                                             decl))))
                     (let ((rhs-node (nth 2 assign)))
                        (if tl-aldor--goto-region
                            ;; Pre-bound as a variable at the region top:
                            ;; writes must survive jumps.
                            (let ((rhs (tl-aldor--wrap-array-literal
                                        abn decl rhs-node
                                        (if (tl-aldor--type-expr-p rhs-node)
                                            (tl-aldor--type-value)
                                          (lower frame rhs-node)))))
                              (if rest
                                  `(Seq (Setq ,name ,rhs)
                                        ,(run rest frame locals))
                                `(Setq ,name ,rhs)))
                           (let ((rhs (tl-aldor--wrap-array-literal
                                       abn decl rhs-node
                                       (if (tl-aldor--type-expr-p rhs-node)
                                           (tl-aldor--type-value)
                                         (lower frame rhs-node)))))
                             (if rest
                                 (if (and (tl-aldor--stable-rhs-p rhs-node)
                                          (not (tl-aldor--handle-type-head-p
                                                (tl-aldor--sefo-head-name
                                                 abn (nth 2 decl)))))
                                     (run rest
                                          (cons (cons name rhs) frame)
                                          (cons name locals))
                                   ;; A handle or mutable value must be
                                   ;; bound once so later writes reach
                                   ;; the same object.
                                   `(Let ((,name ,rhs))
                                      ,(run rest
                                            (cons (cons name name) frame)
                                            (cons name locals))))
                               rhs)))))))))))
             ((tl-abn-node-p elem 'Assign)
              (let ((lhs (nth 1 elem)))
                (cond
                  ;; `name: T := v' declares an implicit local.
                  ((tl-abn-node-p lhs 'Declare)
                   (let* ((name (tl-aldor--decl-name lhs))
                          (rhs-node (nth 2 elem))
                          (rhs (tl-aldor--wrap-array-literal
                                abn lhs rhs-node
                                (if (tl-aldor--type-expr-p rhs-node)
                                    (tl-aldor--type-value)
                                  (lower frame rhs-node)))))
                     (if tl-aldor--goto-region
                         ;; Pre-bound as a variable at the region top.
                         (if rest
                             `(Seq (Setq ,name ,rhs)
                                   ,(run rest frame locals))
                           `(Setq ,name ,rhs))
                       (if rest
                           (if (and (tl-aldor--stable-rhs-p rhs-node)
                                    (not (tl-aldor--handle-type-head-p
                                          (tl-aldor--sefo-head-name
                                           abn (nth 2 lhs)))))
                               (run rest
                                    (cons (cons name rhs) frame)
                                    (cons name locals))
                             ;; A handle/mutable value, allocation, or
                             ;; effectful call: bind a real variable so
                             ;; it is evaluated once, in order, and
                             ;; every reference is the same object.
                             `(Let ((,name ,rhs))
                                ,(run rest
                                      (cons (cons name name) frame)
                                      (cons name locals))))
                         rhs))))
                 ((tl-abn-node-p lhs 'Id)
                  (let* ((name (tl-abn-id-name lhs))
                         (rhs (lower frame (nth 2 elem)))
                         (hit (and name (assq name frame))))
                    (cond
                     ((null name)
                      (signal 'termlisp-aldor-error
                              '("Assignment without a name")))
                     ;; A real variable (parameter or loop-promoted
                     ;; local): write it.
                     ((and hit (eq (cdr hit) name))
                      (if rest
                          `(Seq (Setq ,name ,rhs)
                                ,(run rest frame locals))
                        `(Setq ,name ,rhs)))
                     ;; A domain-level variable: write its shared cell.
                     ((cdr (assq name tl-aldor--domain-vars))
                      (let ((cell (cdr (assq name tl-aldor--domain-vars))))
                        (if rest
                            `(Seq (FieldSet ,cell 0 ,rhs)
                                  ,(run rest frame locals))
                          `(FieldSet ,cell 0 ,rhs))))
                     ;; A call whose result must be evaluated once, in
                     ;; order, becomes a real variable.
                     ((and rest (not (tl-aldor--stable-rhs-p (nth 2 elem))))
                      `(Let ((,name ,rhs))
                         ,(run rest (cons (cons name name) frame)
                               (cons name locals))))
                     ;; Substitution local: rebind.  An unknown name
                     ;; becomes an implicit local, as in Aldor.
                     (rest
                      (run rest (cons (cons name rhs) frame)
                           (if hit locals (cons name locals))))
                     ;; A final assignment evaluates to the value.
                     (t rhs))))
                 ;; r.tag := v on a Record/Union rebinds r to a record
                 ;; with the slot replaced, keeping substitution pure;
                 ;; a loop-promoted receiver is updated as a variable.
                 ;; a(i) := v on an array mutates in place, so a
                 ;; substitution-bound receiver is promoted to a
                 ;; variable covering the rest of the sequence.
                  ((tl-abn-node-p lhs 'Apply)
                   (let* ((kids (cdr lhs))
                          (recv (car kids)))
                     (unless (= (length kids) 2)
                       (signal 'termlisp-aldor-error
                               '("Unsupported assignment target")))
                     (let* ((rname (or (and (tl-abn-node-p recv 'Id)
                                            (tl-abn-id-name recv))
                                       (tl-aldor--recv-var-name recv)))
                            (ty (tl-aldor--resolve-type-alias
                                 abn (tl-aldor--expr-type-sefo abn recv)))
                            (ty-name (tl-aldor--self-domain-name
                                      (and ty
                                           (tl-aldor--sefo-head-name
                                            abn ty))))
                            (hit (and rname (assq rname frame)))
                            (field-p (memq ty-name '(Record Union)))
                            (array-p (memq ty-name
                                           '(PrimitiveArray PackedPrimitiveArray ArrayType Array Vector String)))
                            (set-op (and (not field-p) (not array-p)
                                         (tl-aldor--element-op-target
                                          abn recv 'set! 3))))
                       (unless (or (and rname hit (or field-p array-p))
                                   set-op)
                         (signal 'termlisp-aldor-error
                                 (list (format
                                        "Unsupported assignment target %S"
                                        recv))))
                       (let* ((rhs (lower frame (nth 2 elem)))
                             (identity (and hit (eq (cdr hit) rname))))
                        (cond
                         (field-p
                            (let* ((tag (cadr kids))
                                   (tag-name (and (tl-abn-node-p tag 'Id)
                                                  (tl-abn-id-name tag)))
                                   (idx (and tag-name
                                             (tl-aldor--decl-index
                                              abn
                                              (tl-aldor--sefo-declares ty)
                                              tag-name))))
                              (unless idx
                                (signal 'termlisp-aldor-error
                                        '("Unsupported assignment target")))
                              (let* ((slot (if (eq ty-name 'Union) 1 idx))
                                     (recv-ir (lower frame recv))
                                     (write `(FieldSet ,recv-ir ,slot ,rhs)))
                                (cond
                                 (identity
                                  (if rest
                                      `(Seq (Setq ,rname ,write)
                                            ,(run rest frame locals))
                                    `(Setq ,rname ,write)))
                                 (rest
                                  (run rest
                                       (cons (cons rname write) frame)
                                       locals))
                                 (t write)))))
                         (set-op
                          (let* ((plain (tl-abn-node-p recv 'Id))
                                 (recv-ir (if identity
                                              rname
                                            (lower frame recv)))
                                 (write (list set-op recv-ir
                                              (lower frame (cadr kids))
                                              rhs)))
                            (cond
                             ((or identity (not plain))
                              (if rest
                                  `(Seq ,write ,(run rest frame locals))
                                write))
                             (rest
                              `(Let ((,rname ,(cdr hit))) ,write
                                 ,(run rest
                                       (cons (cons rname rname) frame)
                                       (cons rname locals))))
                             (t `(Let ((,rname ,(cdr hit))) ,write)))))
                         (t
                           ;; Array element: mutate the value in place.
                           ;; A nested receiver (`f(i)(j) := v') lowers
                           ;; the target array expression directly; a
                           ;; plain variable that was substitution-bound
                           ;; is promoted to a real variable.
                           (let* ((plain (tl-abn-node-p recv 'Id))
                                  (arr-ir (if plain
                                              rname
                                            (lower frame recv)))
                                   (write `(ArraySet ,arr-ir
                                                    ,(tl-aldor--array-index-ir
                                                      ty-name
                                                      (lower frame (cadr kids)))
                                                    ,rhs)))
                             (cond
                              ((or identity (not plain))
                               (if rest
                                   `(Seq ,write ,(run rest frame locals))
                                 write))
                              (rest
                               `(Let ((,rname ,(cdr hit))) ,write
                                  ,(run rest
                                        (cons (cons rname rname) frame)
                                        (cons rname locals))))
                              (t `(Let ((,rname ,(cdr hit))) ,write))))))))))
                 ;; Multiple assignment `(a, b) := (e1, e2)': every
                 ;; right-hand side is evaluated against the old
                 ;; bindings, then real variables are written and
                 ;; substitution locals rebound in one step.
                 ((tl-abn-node-p lhs 'Comma)
                  (let* ((targets (cdr lhs))
                         (rhs (nth 2 elem))
                         (rhs-tuple-p (tl-abn-node-p rhs 'Comma))
                         (names
                          (mapcar
                           (lambda (target)
                             (let ((node (if (tl-abn-node-p target 'Declare)
                                             (nth 1 target)
                                           target)))
                               (and (tl-abn-node-p node 'Id)
                                    (tl-abn-id-name node))))
                           targets)))
                    (unless (and targets
                                 (cl-every #'identity names)
                                 (or rhs-tuple-p (consp rhs))
                                 (or (not rhs-tuple-p)
                                     (= (length targets)
                                        (length (cdr rhs)))))
                      (signal 'termlisp-aldor-error
                              '("Unsupported assignment target")))
                    (let* ((temps (cl-loop for i from 0
                                           below (length targets)
                                           collect
                                           (intern (format "%%ta%d" i)))))
                      (let ((frame1 frame)
                            (locals1 locals)
                            (setqs nil))
                        (cl-loop for name in names
                                 for temp in temps
                                 for hit = (assq name frame)
                                 do (if (and hit (eq (cdr hit) name))
                                        (push (list 'Setq name temp)
                                              setqs)
                                      (setq frame1
                                            (cons (cons name temp)
                                                  frame1))
                                      (unless hit
                                        (setq locals1
                                              (cons name locals1)))))
                        (if rhs-tuple-p
                            ;; Syntactic tuple: every right-hand side is
                            ;; evaluated against the old bindings.
                            (let ((vals (mapcar (lambda (n)
                                                  (lower frame n))
                                                (cdr rhs))))
                              `(Let ,(cl-mapcar #'list temps vals)
                                     ,@(nreverse setqs)
                                     ,(if rest
                                          (run rest frame1 locals1)
                                        (car (last temps)))))
                          ;; The right-hand side evaluates to a tuple
                          ;; vector (a call returning multiple values);
                          ;; evaluate it once, then destructure it.
                          (let ((vec (intern "%%tt")))
                            `(Let ((,vec ,(lower frame rhs)))
                               (Let ,(cl-mapcar
                                      #'list temps
                                      (cl-loop for i from 0
                                               below (length temps)
                                               collect
                                               (list 'ArrayRef vec i)))
                                     ,@(nreverse setqs)
                                     ,(if rest
                                          (run rest frame1 locals1)
                                        (car (last temps)))))))))))
                  (t (signal 'termlisp-aldor-error
                             (list (format
                                    "Unsupported assignment target %S"
                                    lhs)))))))
              ;; A function or constant define nested in a sequence
              ;; binds a name for the rest of the sequence.
              ((tl-abn-node-p elem 'Define)
               (let ((decl (nth 1 elem))
                     (value (nth 2 elem)))
                 (cond
                  ;; `MACRO ==> expr' is compile-time only.
                  ((tl-abn-node-p decl 'Id)
                   (run rest frame locals))
                  ((not (tl-abn-node-p decl 'Declare))
                   (signal 'termlisp-aldor-error
                           (list (format
                                  "Unsupported sequence element |%s|"
                                  (car elem)))))
                  (t
                   (let ((name (tl-aldor--decl-name decl)))
                     (cond
                      ((tl-abn-node-p value 'Lambda)
                       (let ((ir (tl-aldor--lower-lambda abn value frame)))
                         (if rest
                             ;; Bind before building the closure so a
                             ;; recursive local can call itself; Emacs
                             ;; Lisp `let' alone would not capture it.
                             `(Let ((,name nil))
                                (Setq ,name ,ir)
                                ,(run rest
                                      (cons (cons name name) frame)
                                      (cons name locals)))
                           `(Let ((,name ,ir)) nil))))
                      ((tl-aldor--type-expr-p value)
                       (run rest
                            (cons (cons name (tl-aldor--type-value)) frame)
                            locals))
                       (t
                        (let ((rhs (lower frame value)))
                          (if rest
                              `(Let ((,name ,rhs))
                                 ,(run rest (cons (cons name rhs) frame)
                                   (cons name locals)))
                            rhs)))))))))
               ;; Empty elements carry no runtime meaning.
              ((null elem)
              (run rest frame locals))
             ;; `return e' throws to the function catch; anything
             ;; after it is unreachable.
             ((tl-abn-node-p elem 'Return)
              (lower frame elem))
             ;; Nested sequences flatten into this one; a bare
             ;; declaration binds nothing at runtime.
             ((tl-abn-node-p elem 'Sequence)
              (run (append (cdr elem) rest) frame locals))
             ((tl-abn-node-p elem 'Import)
              (setq tl-aldor--import-env
                    (append (tl-aldor--import-bindings abn elem)
                            tl-aldor--import-env))
              (run rest frame locals))
             ((memq (car elem) '(Inline Declare Export
                                 ForeignImport ForeignExport Default))
              (run rest frame locals))
             ((tl-abn-node-p elem 'Exit)
              (let* ((test-node (nth 1 elem))
                     (condition (if (tl-abn-node-p test-node 'Test)
                                    (nth 1 test-node)
                                  test-node)))
                `(if ,(lower frame condition)
                     ,(if (nth 2 elem)
                          (lower frame (nth 2 elem))
                        nil)
                   ,(if rest
                        (run rest frame locals)
                      nil))))
            ((tl-abn-node-p elem 'Repeat)
             (pcase-let ((`(,frame1 ,locals1 ,binds ,core)
                          (tl-aldor--prepare-repeat abn elem frame
                                                    locals)))
               (cond ((and binds rest)
                      `(Let ,binds ,core ,(run rest frame1 locals1)))
                     (binds `(Let ,binds ,core))
                     (rest `(Seq ,core ,(run rest frame1 locals1)))
                     (t core))))
            ;; Statement-position control flow and effectful calls: the
            ;; lowered form runs for its effects, then the rest.  A
            ;; yield runs for its cons; a generate for its list build.
             ((and rest (memq (car elem)
                              '(If Break Iterate Apply Yield Generate
                                  Where Assert Goto)))
              `(Seq ,(lower frame elem) ,(run rest frame locals)))
            (t
             (when rest
               (signal 'termlisp-aldor-error
                       (list (format "Unsupported sequence element |%s|"
                                     (car elem)))))
             (lower frame elem))))))
       ;; A sequence with gotos becomes a labeled dispatch: statements
       ;; lower into segments, each guarded by a program counter, with
       ;; every name the region writes pre-bound as a variable at the
       ;; top so jumps cannot read a stale substitution.
       (if (and (not tl-aldor--goto-region)
                (tl-aldor--contains node 'Goto))
           (let* ((pre (tl-aldor--goto-prebind-names node))
                  (frame1 (append (mapcar (lambda (n) (cons n n)) pre)
                                  env))
                  (locals1 (append pre locals))
                  (segs (tl-aldor--split-labels (cdr node)))
                  (tl-aldor--goto-region t)
                  (branches nil)
                  (nsegs (length segs))
                  (i 0))
             (dolist (seg segs)
               (let* ((bound (car seg))
                      (elems (cdr seg))
                      (lastp (= i (1- nsegs)))
                      (body (cond ((null elems) nil)
                                  (t (run elems frame1 locals1))))
                      (next (unless lastp (car (nth (1+ i) segs))))
                      (advance (if lastp
                                   `(Throw tl-seq-done nil)
                                 `(Setq %pc (quote ,next)))))
                 (push `(if (eq %pc (quote ,bound))
                            (Seq (Setq %seqv ,body)
                                 ,advance))
                       branches)
                 (setq i (1+ i))))
             (let ((chain '(error "invalid goto target")))
               (dolist (b branches)
                 (setq chain (append b (list chain))))
               `(Let ((%pc (quote start))
                      (%seqv nil)
                      ,@(mapcar (lambda (n) (list n nil)) pre))
                  (Catch tl-seq-done
                    (While True
                      (Catch tl-seq-next
                        ,chain)))
                  %seqv)))
         (run (cdr node) env locals)))))

(provide 'termlisp-aldor)
;;; termlisp-aldor.el ends here
