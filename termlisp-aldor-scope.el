;;; termlisp-aldor-scope.el --- written-declaration scope pass for parsed Aldor -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; `aldor -Fabn' annotates every identifier with a syme whose type is
;; the compiler's inferred type.  The in-process parser has only the
;; declarations the user wrote, and the lowering reads those types in
;; five places (see B1 in TODO.md).  This pass recovers the written
;; subset: top-level definitions, parameters, local declarations and
;; local type aliases become a lexical environment, and each Id is
;; annotated with a syme of the same shape the ABN reader produces.
;; Types are spliced directly instead of through the sefo table, which
;; `tl-abn-syme-type' already understands.
;;
;; Expression shapes that carry a type without an Id to annotate -- a
;; lambda, the result of an application, a bracket literal -- are kept
;; in `tl-aldor-scope--node-types', because the parser's positional
;; accessors index a node's cdr.
;;
;; What the pass cannot recover stays unannotated on purpose; the
;; built-in compilation path refuses an application whose head has no
;; syme type rather than guessing.

;;; Code:

(require 'cl-lib)
(require 'termlisp-abn)
(require 'termlisp-aldor-asy)

(defun tl-aldor-scope--canonical-name (name)
  "Return NAME as the `-Fabn' reader writes it.
The reference S-expression writer downcases an identifier that has no
lowercase letters, so `D' reaches the lowering as `d' while `Abc'
keeps its spelling.  Macro expansion and name resolution use the same
canonical symbol on both sides."
  (let ((text (and name (symbol-name name))))
    (if (and text (let ((case-fold-search nil))
                    (not (string-match-p "[a-z]" text))))
        (intern (downcase text))
      name)))

(defun tl-aldor-scope-canonicalize (node)
  "Return NODE with identifiers spelled as `-Fabn' writes them.
Only the name cell changes; positions and structure are untouched.
This is a no-op for names that already carry a lowercase letter."
  (when (consp node)
    (if (eq (car node) 'Id)
        (let* ((old (tl-abn-id-name node))
               (new (tl-aldor-scope--canonical-name old)))
          (when (and old (not (eq old new)))
            (let ((syme (tl-abn-id-syme node)))
              (when syme
                (let ((cell (assq 'name syme)))
                  (when cell (setcdr cell new)))))
            (let ((cell (assq 'name (cdr node))))
              (if cell
                  (setcdr cell new)
                (setcdr node (cons (cons 'name new) (cdr node)))))))
      (when (listp (cdr node))
        (mapc #'tl-aldor-scope-canonicalize (cdr node)))))
  node)

(defun tl-aldor-scope--id-name (node)
  "Return the name of Id NODE, or nil."
  (and (tl-abn-node-p node 'Id) (tl-abn-id-name node)))

(defun tl-aldor-scope--contains-node-p (tree node)
  "Return non-nil when TREE contains NODE by identity.
A binding whose type mentions the identifier it types -- the domain
`->' declared as `->(A, R)' -- would make the annotation point back at
itself, so such a type is not spliced.  The walk keeps a visited table
because already-annotated trees may share structure."
  (let ((seen (make-hash-table :test #'eq)))
    (cl-labels
        ((walk (sub)
           (cond
            ((eq sub node) t)
            ((not (consp sub)) nil)
            ((gethash sub seen) nil)
            (t
             (puthash sub t seen)
             (or (walk (car sub)) (walk (cdr sub)))))))
      (walk tree))))

(defun tl-aldor-scope--annotate (id entry)
  "Annotate Id ID with the syme described by ENTRY.
ENTRY is (NAME SRCPOS . TYPE), as the scope tables store it.  A syme
that already carries a type is left alone because the reference
reader's annotations are richer than anything this pass can rebuild; a
name-only syme still gains the written type when one is available."
  (when (tl-abn-node-p id 'Id)
    (let* ((syme (tl-abn-id-syme id))
           (type (cddr entry))
           (type (and type
                      (not (tl-aldor-scope--contains-node-p type id))
                      type)))
      (cond
       ((null syme)
        (let ((new (list (cons 'name (tl-abn-id-name id)))))
          (let ((srcpos (tl-abn-id-srcpos id)))
            (when srcpos
              (push (cons 'srcpos srcpos) new)))
          (when entry
            (push (cons 'bound t) new))
          (when type
            (push (cons 'type type) new))
          (setcdr id (append (cdr id) (list (cons 'syme new))))))
       (t
        (when (and entry (not (assq 'bound syme)))
          (setcdr id
                  (mapcar (lambda (ann)
                            (if (eq (car-safe ann) 'syme)
                                (cons 'syme
                                      (append (cdr ann)
                                              (list (cons 'bound t))))
                              ann))
                          (cdr id))))
        (when (and type (not (assq 'type syme)))
          (setcdr id
                  (mapcar (lambda (ann)
                            (if (eq (car-safe ann) 'syme)
                                (cons 'syme
                                      (append (cdr ann)
                                              (list (cons 'type type))))
                              ann))
                          (cdr id))))))))
  id)

(defun tl-aldor-scope--unwrap (type)
  "Strip Define/Label/Declare wrappers from TYPE."
  (while (memq (car-safe type) '(Define Label Declare))
    (setq type (nth 2 type)))
  type)

(defvar tl-aldor-scope--external-names nil
  "Hash table of names that come from an import rather than this file.
The lowering emits such a name as a call, but the IR verifier cannot
see a definition for it; `tl-aldor-source' accepts this table as its
external set.  The scope pass resets it on every run.")

(defun tl-aldor-scope-external-names ()
  "Return the hash table of imported names recorded by the last pass."
  (or tl-aldor-scope--external-names
      (make-hash-table :test #'eq)))

(defun tl-aldor-scope--note-external (name)
  "Record NAME as supplied by an import."
  (when (and name tl-aldor-scope--external-names)
    (puthash name t tl-aldor-scope--external-names))
  name)

(defun tl-aldor-scope--import-domain (node)
  "Return the domain named by the import NODE, or nil.
`import from D' keeps D in the second child; a qualified or applied
domain is reduced to its head name."
  (when (eq (car-safe node) 'Import)
    (let ((domain (nth 2 node)))
      (while (memq (car-safe domain) '(Qualify RestrictTo PretendTo))
        (setq domain (nth 1 domain)))
      (cond
       ((tl-abn-node-p domain 'Id) (tl-abn-id-name domain))
       ((tl-abn-node-p domain 'Apply)
        (let ((head (nth 1 domain)))
          (and (tl-abn-node-p head 'Id) (tl-abn-id-name head))))))))

(defvar tl-aldor-scope--node-types nil
  "Hash table from expression nodes to inferred types.
`tl-aldor-scope-annotate' installs a fresh table on each run and the
lowering reads it through `tl-aldor-scope--node-type'.  The parser's
positional accessors index the cdr of a node, so an inferred type must
not be spliced into the tree itself.")

(defun tl-aldor-scope--node-type (node)
  "Return the type inferred for NODE by the last scope pass, or nil."
  (and tl-aldor-scope--node-types
       (consp node)
       (gethash node tl-aldor-scope--node-types)))

(defun tl-aldor-scope--note-type (node type)
  "Record TYPE as the inferred type of NODE.
The lowering reads this on expressions that are not Ids (a lambda, an
application result, a block), the way `-Fabn' keeps a static type for
them."
  (when (and tl-aldor-scope--node-types (consp node) type)
    (puthash node type tl-aldor-scope--node-types))
  node)

(defun tl-aldor-scope--name-type (name env globals)
  "Return the type bound to NAME in ENV or GLOBALS, or nil."
  (or (cddr (assq name env))
      (cddr (assq name globals))))

(defun tl-aldor-scope--arrow-p (type)
  "Return non-nil when TYPE is an arrow type."
  (tl-aldor-scope--arrow-head-p type))

(defun tl-aldor-scope--field-type (abn type tag)
  "Return the declared type of field TAG in Record/Union TYPE.
ABN is unused but mirrors the lowering helper's shape."
  (ignore abn)
  (let* ((type (tl-aldor-scope--unwrap type))
         (declares (and (tl-abn-node-p type 'Apply)
                        (or (eq (tl-aldor-scope--id-name (nth 1 type)) 'Record)
                            (eq (tl-aldor-scope--id-name (nth 1 type)) 'Union))
                        (cl-remove-if-not
                         (lambda (x) (tl-abn-node-p x 'Declare))
                         (cddr type))))
         (decl (and declares
                    (cl-find tag declares
                             :key (lambda (d)
                                    (tl-aldor-scope--id-name (nth 1 d)))))))
    (and decl (nth 2 decl))))

(defun tl-aldor-scope--lambda-type (lambda body-type)
  "Return the arrow type of LAMBDA, using BODY-TYPE when it has none."
  (let ((params (nth 1 lambda))
        (rtype (nth 2 lambda)))
    (when (tl-abn-node-p rtype 'Nothing)
      (setq rtype body-type))
    (when rtype
      (tl-abn-node 'Apply (tl-abn-id '->) params rtype))))

(defun tl-aldor-scope--infer-type (node env globals)
  "Return the static type of expression NODE under ENV and GLOBALS.
Only the shapes the lowering can use are inferred: identifiers,
lambdas, applications whose head has an arrow type, projections of a
written Record/Union type, and the wrappers that pass a type through.
Anything else stays untyped instead of being guessed."
  (or (tl-aldor-scope--node-type node)
      (cond
       ((not (consp node)) nil)
       ((eq (car node) 'Id)
        (tl-aldor-scope--name-type (tl-abn-id-name node) env globals))
       ((eq (car node) 'Declare) (nth 2 node))
       ((memq (car node) '(Define Declare))
        (let ((decl (nth 1 node)))
          (and (tl-abn-node-p decl 'Declare) (nth 2 decl))))
       ((eq (car node) 'Lambda)
        (tl-aldor-scope--lambda-type
         node (tl-aldor-scope--infer-type (nth 3 node) env globals)))
       ((eq (car node) 'Where)
        (tl-aldor-scope--infer-type (nth 2 node) env globals))
       ((eq (car node) 'Sequence)
        (let ((last nil))
          (dolist (child (cdr node))
            (unless (tl-abn-node-p child 'Nothing)
              (setq last child)))
          (tl-aldor-scope--infer-type last env globals)))
       ((eq (car node) 'Label)
        (tl-aldor-scope--infer-type (nth 2 node) env globals))
       ((memq (car node) '(Test Exit Return))
        (tl-aldor-scope--infer-type (nth 1 node) env globals))
       ((memq (car node) '(PretendTo RestrictTo CoerceTo Qualify))
        ;; The second operand is the target type; the value's static
        ;; type is that type, not the source's.
        (nth 2 node))
       ((eq (car node) 'Assign)
        (tl-aldor-scope--infer-type (nth 2 node) env globals))
       ((eq (car node) 'Apply)
        (let* ((head (nth 1 node))
               (ty (tl-aldor-scope--infer-type head env globals))
               (ty (tl-aldor-scope--unwrap ty))
               (head-name (tl-aldor-scope--id-name
                           (if (tl-abn-node-p ty 'Apply) (nth 1 ty) ty))))
          (cond
           ((and ty (tl-aldor-scope--arrow-p ty))
            (let ((result (nth 3 ty)))
              (unless (tl-abn-node-p result 'Nothing) result)))
           ((and (memq head-name '(Record Union))
                 (= (length node) 3)
                 (tl-abn-node-p (nth 2 node) 'Id))
            (tl-aldor-scope--field-type
             nil ty (tl-abn-id-name (nth 2 node))))))))))

(defun tl-aldor-scope--arrow-head-p (type)
  "Return non-nil when TYPE is an arrow application."
  (let ((type (tl-aldor-scope--unwrap type)))
    (and (tl-abn-node-p type 'Apply)
         (eq (tl-aldor-scope--id-name (nth 1 type)) '->))))

(defun tl-aldor-scope--params (type)
  "Return the parameter Declare nodes of arrow TYPE."
  (let ((type (tl-aldor-scope--unwrap type)))
    (when (tl-aldor-scope--arrow-head-p type)
      (let ((params (nth 2 type)))
        (cond ((tl-abn-node-p params 'Comma) (cdr params))
              ((tl-abn-node-p params 'Declare) (list params))
              ((tl-abn-node-p params 'Nothing) nil)
              (t nil))))))

(defun tl-aldor-scope--binding (decl)
  "Return (NAME . (SRCPOS . TYPE)) for a Declare DECL, or nil."
  (when (tl-abn-node-p decl 'Declare)
    (let ((id (nth 1 decl)))
      (when (tl-abn-node-p id 'Id)
        (let ((name (tl-abn-id-name id)))
          (and name
               (cons name (cons (tl-abn-id-srcpos id) (nth 2 decl)))))))))

(defun tl-aldor-scope--declares (node)
  "Return the Declare nodes in NODE, flattening the wrappers they use.
An import list reaches the parser as a `With' whose within half is a
`Declare', a `Sequence' of them, or `Nothing'."
  (cond
   ((not (consp node)) nil)
   ((eq (car node) 'Declare) (list node))
   ((eq (car node) 'With) (tl-aldor-scope--declares (nth 2 node)))
   ((memq (car node) '(Sequence Comma Local Default))
    (apply #'append (mapcar #'tl-aldor-scope--declares (cdr node))))
   (t nil)))

(defun tl-aldor-scope--import-declares (node)
  "Return the Declare nodes an import NODE binds explicitly.
`Import' keeps its list in a `With'; `ForeignImport' and `Builtin'
keep it directly.  An import with no list (`import from D') binds no
source-written names and yields nil."
  (pcase (car-safe node)
    ('Import (tl-aldor-scope--declares (nth 1 node)))
    ((or 'ForeignImport 'Builtin) (tl-aldor-scope--declares (nth 1 node)))
    (_ nil)))

(defun tl-aldor-scope--define-binding (node)
  "Return the scope entry a Define NODE introduces, or nil.
Besides a `Declare', a type alias (`R == Record(...)') is a Define whose
left side is a bare Id; its value expression is the aliased type."
  (let ((decl (nth 1 node)))
    (cond
     ((tl-abn-node-p decl 'Id)
      (let ((name (tl-abn-id-name decl)))
        (and name
             (cons name (cons (tl-abn-id-srcpos decl) (nth 2 node))))))
     (t (tl-aldor-scope--binding decl)))))

(defun tl-aldor-scope--collect (node table)
  "Add the top-level definitions of NODE to TABLE.
The table maps NAME to (SRCPOS . TYPE-DECLARATION).  Domain members
under `With'/`Add' are not file-scope names and are not collected."
  (cond
   ((not (consp node)) table)
   ((eq (car node) 'Sequence)
    (dolist (child (cdr node))
      (setq table (tl-aldor-scope--collect child table)))
    table)
   ((eq (car node) 'Local)
    (dolist (child (cdr node))
      (setq table (tl-aldor-scope--collect child table)))
    table)
   ((eq (car node) 'Define)
    (let ((entry (tl-aldor-scope--define-binding node)))
      (if (and entry (not (assq (car entry) table)))
          (cons entry table)
        table)))
   ((memq (car node) '(With Add Import Export Inline Extend)) table)
   (t table)))

(defun tl-aldor-scope--walk-type (type globals &optional local)
  "Annotate the Ids inside type expression TYPE from GLOBALS or LOCAL."
  (cond
   ((not (consp type)) type)
   ((eq (car type) 'Id)
    (tl-aldor-scope--annotate
     type (or (assq (tl-abn-id-name type) local)
              (assq (tl-abn-id-name type) globals))))
   ((eq (car type) 'Declare)
    (tl-aldor-scope--annotate (nth 1 type)
                              (tl-aldor-scope--binding type))
    (tl-aldor-scope--walk-type (nth 2 type) globals local))
   ((not (listp (cdr type))) type)
   (t
    (mapc (lambda (child)
            (tl-aldor-scope--walk-type child globals local))
          (cdr type))))
  type)

(defun tl-aldor-scope--bind-params (params env globals)
  "Annotate PARAMS, resolving types in ENV or GLOBALS, and extend ENV."
  (dolist (decl params)
    (let ((entry (tl-aldor-scope--binding decl)))
      (when entry
        (tl-aldor-scope--walk-type (nth 2 decl) globals env)
        (tl-aldor-scope--annotate (nth 1 decl) entry)
        (push entry env))))
  env)

(defun tl-aldor-scope--extend (node env globals)
  "Extend ENV with the binding NODE introduces, resolving types in GLOBALS."
  (cond
   ((not (consp node)) env)
   ((eq (car node) 'Define)
    (let ((entry (tl-aldor-scope--define-binding node)))
      (if entry (cons entry env) env)))
   ((eq (car node) 'Local)
    (let ((inner (nth 1 node)))
      (cond
       ((tl-abn-node-p inner 'Define)
        (tl-aldor-scope--extend inner env globals))
       ((tl-abn-node-p inner 'Sequence)
        (dolist (child (cdr inner))
          (setq env (tl-aldor-scope--extend child env globals)))
        env)
       ((and (tl-abn-node-p inner 'Assign)
             (tl-abn-node-p (nth 1 inner) 'Declare))
        (let ((entry (tl-aldor-scope--binding (nth 1 inner))))
          (if entry (cons entry env) env)))
       (t env))))
   ((memq (car node) '(Import ForeignImport Builtin))
    ;; An import list is written in the importing file, so its names
    ;; and types need no archive: bind them for the following forms.
    (dolist (decl (tl-aldor-scope--import-declares node))
      (let ((entry (tl-aldor-scope--binding decl)))
        (when entry
          (tl-aldor-scope--note-external (car entry))
          (setq env (cons entry env)))))
    ;; `import from D' writes no list: D's exports come from its
    ;; installed `.asy' summary.  An explicit list does not import the
    ;; rest of D, so only the bare form consults the archive.
    (when (and (eq (car node) 'Import)
               (let ((list (nth 1 node)))
                 (or (null list)
                     (tl-abn-node-p list 'Nothing))))
      (dolist (entry (tl-aldor-asy-exports
                      (tl-aldor-scope--import-domain node)))
        (unless (assq (car entry) env)
          (tl-aldor-scope--note-external (car entry))
          (setq env (cons entry env)))))
    env)
   ((and (tl-abn-node-p node 'Assign)
         (tl-abn-node-p (nth 1 node) 'Declare))
    (let ((entry (tl-aldor-scope--binding (nth 1 node))))
      (if entry (cons entry env) env)))
   ((and (tl-abn-node-p node 'Assign)
         (tl-abn-node-p (nth 1 node) 'Id))
    (let* ((id (nth 1 node))
           (name (tl-abn-id-name id))
           (type (tl-aldor-scope--infer-type node env globals)))
      (if (and name type)
          (cons (cons name (cons (tl-abn-id-srcpos id) type)) env)
        env)))
   ((and (tl-abn-node-p node 'Assign)
         (tl-abn-node-p (nth 1 node) 'Comma))
    ;; `(a, b) := e' binds every target for the rest of the sequence.
    ;; The tuple's component types are not recoverable without the
    ;; right-hand side's Record shape, so the entries carry the source
    ;; position only; the lowerer still destructures the value itself.
    (dolist (target (cdr (nth 1 node)))
      (let ((name (and (tl-abn-node-p target 'Id)
                       (tl-abn-id-name target))))
        (when name
          (setq env (cons (cons name
                                (cons (tl-abn-id-srcpos target) nil))
                          env)))))
    env)
   (t env)))

(defun tl-aldor-scope--literal-list-type (node env globals)
  "Return the `List E' type of a bracket literal NODE, or nil.
The elements of a literal list have one type even when the literal
appears in a loop generator, where no written type reaches the node.
ENV and GLOBALS resolve the element type names."
  (when (and (tl-abn-node-p node 'Apply)
             (let ((head (nth 1 node)))
               (and (tl-abn-node-p head 'Id)
                    (eq (tl-abn-id-name head) 'bracket))))
    (let ((first (nth 2 node)))
      (let ((elt (or (tl-aldor-scope--literal-list-type first env globals)
                     (tl-aldor-scope--infer-type first env globals))))
        (and elt
             (list 'Apply
                   (list 'Id (cons 'name 'List))
                   elt))))))

(defun tl-aldor-scope--generator-element-type (gen env globals)
  "Return the element type produced by generator GEN under ENV and GLOBALS, or nil."
  (or (tl-aldor-scope--literal-list-type gen env globals)
      (let ((ty (tl-aldor-scope--unwrap
                 (tl-aldor-scope--infer-type gen env globals))))
        (when (and (tl-abn-node-p ty 'Apply)
                   (tl-abn-node-p (nth 1 ty) 'Id)
                   (eq (tl-abn-id-name (nth 1 ty)) 'List))
          (nth 2 ty)))))

(defun tl-aldor-scope--bind-generator (iter env globals)
  "Walk the For ITER and return ENV extended with its loop variable.
The generator's element type types every reference to the variable in
the loop body, so a selector such as `l.0' resolves to `apply$List'.
GLOBALS resolves the type names in ITER."
  (let* ((lhs0 (nth 1 iter))
         (lhs (if (tl-abn-node-p lhs0 'Free) (nth 1 lhs0) lhs0))
         (gen (nth 2 iter))
         (filter (nth 3 iter)))
    (tl-aldor-scope--walk lhs env globals)
    (tl-aldor-scope--walk gen env globals)
    (when filter
      (tl-aldor-scope--walk filter env globals))
    (let* ((name (and (tl-abn-node-p lhs 'Id) (tl-abn-id-name lhs)))
           (type (tl-aldor-scope--generator-element-type gen env globals)))
      (if name
          (let ((entry (cons name (cons (tl-abn-id-srcpos lhs) type))))
            (tl-aldor-scope--annotate lhs entry)
            (cons entry env))
        env))))

(defun tl-aldor-scope--walk (node env globals)
  "Annotate NODE with the lexical ENV and file-scope GLOBALS."
  (cond
   ((not (consp node)) nil)
   ((eq (car node) 'Id)
    (tl-aldor-scope--annotate node (assq (tl-abn-id-name node) env))
    (tl-aldor-scope--note-type
     node (tl-aldor-scope--name-type (tl-abn-id-name node) env globals)))
   ((eq (car node) 'Declare)
    (tl-aldor-scope--walk-type (nth 2 node) globals env)
    (tl-aldor-scope--annotate
     (nth 1 node) (tl-aldor-scope--binding node)))
   ((eq (car node) 'Define)
    (let ((decl (nth 1 node)))
      (if (tl-abn-node-p decl 'Id)
          ;; A type alias: its value is a type expression, not code.
          (let ((entry (or (assq (tl-abn-id-name decl) env)
                           (assq (tl-abn-id-name decl) globals))))
            (when entry
              (tl-aldor-scope--annotate decl entry))
            (tl-aldor-scope--walk-type (nth 2 node) globals env))
        (let* ((entry (tl-aldor-scope--binding decl))
               (type (and (tl-abn-node-p decl 'Declare) (nth 2 decl)))
               (body-env env))
          (when entry
            (tl-aldor-scope--annotate (nth 1 decl) entry)
            (setq body-env (cons entry body-env)))
          (when type
            (tl-aldor-scope--walk-type type globals env)
            (setq body-env
                  (tl-aldor-scope--bind-params
                   (tl-aldor-scope--params type) body-env globals))
            ;; A domain's `with { ... }' names are visible in its
            ;; implementing body, so one method can call another.
            (dolist (member (tl-aldor-scope--declares type))
              (let ((member-entry (tl-aldor-scope--binding member)))
                (when member-entry
                  (setq body-env (cons member-entry body-env))))))
          (tl-aldor-scope--walk (nth 2 node) body-env globals)
          (when (and type
                     (not (memq (car-safe (nth 2 node))
                                '(Add With Extend))))
            ;; The declared type also types the value expression; a
            ;; bracket literal (`[7, true]') is lowered through it.
            (tl-aldor-scope--note-type (nth 2 node) type))
          (tl-aldor-scope--note-type node type)))))
   ((eq (car node) 'Lambda)
    (let* ((params (nth 1 node))
           (decls (cond ((tl-abn-node-p params 'Comma) (cdr params))
                        ((tl-abn-node-p params 'Declare) (list params))
                        (t nil)))
           (body-env (tl-aldor-scope--bind-params decls env globals)))
      (tl-aldor-scope--walk (nth 2 node) env globals)
      (tl-aldor-scope--walk (nth 3 node) body-env globals)
      (tl-aldor-scope--note-type
       node (tl-aldor-scope--lambda-type
             node (tl-aldor-scope--infer-type (nth 3 node) body-env globals)))))
   ((eq (car node) 'Assign)
    (tl-aldor-scope--walk (nth 1 node) env globals)
    (tl-aldor-scope--walk (nth 2 node) env globals)
    (let* ((lhs (nth 1 node))
           (rhs (nth 2 node))
           (type (if (and (tl-abn-node-p lhs 'Declare) (nth 2 lhs))
                     (nth 2 lhs)
                   (tl-aldor-scope--infer-type rhs env globals))))
      (when type
        (tl-aldor-scope--note-type rhs type)
        (if (tl-abn-node-p lhs 'Id)
            (tl-aldor-scope--annotate
             lhs (cons (tl-abn-id-name lhs)
                       (cons (tl-abn-id-srcpos lhs) type)))
          (tl-aldor-scope--note-type node type)))))
   ((eq (car node) 'Sequence)
    (let ((local env))
      (dolist (child (cdr node))
        (tl-aldor-scope--walk child local globals)
        (setq local (tl-aldor-scope--extend child local globals)))
      (tl-aldor-scope--note-type
       node (tl-aldor-scope--infer-type node env globals))))
   ((eq (car node) 'Label)
    (tl-aldor-scope--walk (nth 1 node) env globals)
    (tl-aldor-scope--walk (nth 2 node) env globals)
    (tl-aldor-scope--note-type
     node (tl-aldor-scope--infer-type node env globals)))
   ((eq (car node) 'Where)
    (let ((inner (tl-aldor-scope--extend (nth 1 node) env globals)))
      (tl-aldor-scope--walk (nth 1 node) env globals)
      (tl-aldor-scope--walk (nth 2 node) inner globals))
    (tl-aldor-scope--note-type
     node (tl-aldor-scope--infer-type node env globals)))
   ((eq (car node) 'Exit)
    ;; `(Exit (Test (Has T (with { op: ... }))) value)': the value runs
    ;; only when T has the category, and may call the names declared
    ;; there.  They are dynamic methods of T, so they are external.
    (let* ((cond-node (nth 1 node))
           (test (if (tl-abn-node-p cond-node 'Test)
                     (nth 1 cond-node)
                   cond-node))
           (has (and (tl-abn-node-p test 'Has) (nth 2 test)))
           (local env))
      (when (tl-abn-node-p has 'With)
        (dolist (decl (tl-aldor-scope--declares (nth 2 has)))
          (let ((entry (tl-aldor-scope--binding decl)))
            (when entry
              (tl-aldor-scope--note-external (car entry))
              (setq local (cons entry local))))))
      (tl-aldor-scope--walk (nth 1 node) env globals)
      (when (nth 2 node)
        (tl-aldor-scope--walk (nth 2 node) local globals)))
    (tl-aldor-scope--note-type
     node (tl-aldor-scope--infer-type node env globals)))
   ((eq (car node) 'Repeat)
    ;; A generator binds its variable for the loop body; the type comes
    ;; from the generator's elements (or a literal list's elements).
    (let ((local env))
      (dolist (iter (nthcdr 2 node))
        (if (tl-abn-node-p iter 'For)
            (setq local (tl-aldor-scope--bind-generator iter local globals))
          (tl-aldor-scope--walk iter local globals)))
      (tl-aldor-scope--walk (nth 1 node) local globals))
    (tl-aldor-scope--note-type
     node (tl-aldor-scope--infer-type node env globals)))
   ((eq (car node) 'Collect)
    (let* ((for (nth 2 node))
           (local (if (tl-abn-node-p for 'For)
                      (tl-aldor-scope--bind-generator for env globals)
                    env)))
      (unless (tl-abn-node-p for 'For)
        (tl-aldor-scope--walk for env globals))
      (tl-aldor-scope--walk (nth 1 node) local globals))
    (tl-aldor-scope--note-type
     node (tl-aldor-scope--infer-type node env globals)))
   ((memq (car node) '(Import ForeignImport Builtin))
    (dolist (decl (tl-aldor-scope--import-declares node))
      (tl-aldor-scope--walk-type (nth 2 decl) globals env)
      (tl-aldor-scope--annotate (nth 1 decl) (tl-aldor-scope--binding decl))))
   ((eq (car node) 'With)
    ;; The base is a type; the within half declares the domain's
    ;; members, whose names a following implementing body inherits.
    (tl-aldor-scope--walk (nth 2 node) env globals)
    (tl-aldor-scope--note-type node (tl-aldor-scope--infer-type node env globals)))
   ((eq (car node) 'Add)
    ;; `(Add BASE BODY)': BASE, when present, is a domain expression or
    ;; a With of declarations; BODY holds the implementations.
    (tl-aldor-scope--walk (nth 1 node) env globals)
    (tl-aldor-scope--walk (nth 2 node) env globals)
    (tl-aldor-scope--note-type node (tl-aldor-scope--infer-type node env globals)))
   ((eq (car node) 'Extend)
    (tl-aldor-scope--walk (nth 1 node) env globals)
    (tl-aldor-scope--note-type node (tl-aldor-scope--infer-type node env globals)))
   ((memq (car node) '(Export Inline))
    ;; Export lists and inline aliases are type-level declarations.
    nil)
   ((eq (car node) 'Documented)
    (tl-aldor-scope--walk (nth 1 node) env globals))
   ((not (listp (cdr node))) nil)
   (t
    (mapc (lambda (child) (tl-aldor-scope--walk child env globals))
          (cdr node))
    (tl-aldor-scope--note-type
     node (tl-aldor-scope--infer-type node env globals)))))

;;;###autoload
(defun tl-aldor-scope-annotate (tree)
  "Return TREE with written-declaration symes spliced into its Ids.
Names are first canonicalised to the spelling `aldor -Fabn` writes.
This is the parser-only substitute for the reference compiler's
inferred annotations.  Recoverable types come from `Define',
`Declare', arrow parameters, lambdas, applications of typed values and
local type aliases; an Id with no recoverable type is left without one
so the caller can refuse it instead of guessing.  Expression types that
have no Id to hang a syme on are kept in
`tl-aldor-scope--node-types' for the lowering that follows."
  (let ((tree (tl-aldor-scope-canonicalize tree)))
    (let ((globals (tl-aldor-scope--collect tree nil)))
      (setq tl-aldor-scope--node-types (make-hash-table :test #'eq))
      (setq tl-aldor-scope--external-names (make-hash-table :test #'eq))
      (tl-aldor-scope--walk tree globals globals))
    tree))

(provide 'termlisp-aldor-scope)
;;; termlisp-aldor-scope.el ends here
