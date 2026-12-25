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
;;
;; A name may denote several declarations at once: an operator such as
;; `<<' is overloaded by its parameter types, and `import from' can
;; contribute every overload exported by a domain.  The environment
;; therefore keeps all candidates and selects one by the call's arity,
;; actual argument types and expected result type.  Domain exports are
;; taken from the written category and from the installed `.asy'
;; summaries, so a method body sees the operations of its own domain
;; (including inherited categories) without an archive body.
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

(defvar tl-aldor-scope--self-domain nil
  "Name of the domain whose body is being walked, or nil.
The self type `%' denotes this domain.")

(defvar tl-aldor-scope--domain-values nil
  "Hash table from a source domain or category name to its body value.
The value is the `With'/`Add' expression of the definition, used to
recover category members written in the same file.")

(defvar tl-aldor-scope--domain-params nil
  "Hash table from a source domain name to its type parameter names.")

(defvar tl-aldor-scope--parameter-defaults nil
  "Alist from a parameter name to its `default' type in the current domain.
A parameter written without a type annotation takes the type named by
a `default' declaration of the same parameter name; inside a domain
body it otherwise takes the self type `%'.")

(defvar tl-aldor-scope--unresolved nil
  "List of (NAME SRCPOS) entries left unbound by the last scope pass.
Each Id is recorded once at its own source position, so a caller can
report an unresolved name instead of silently interning it.")

(defvar tl-aldor-scope--unresolved-seen nil
  "Hash table used to record each unresolved name/position once.")

(defvar tl-aldor-scope--syme-cache nil
  "Cache of canonical declaration symes for the current pass.
Keys are (NAME SRCPOS), and values are syme alists.  A use site points
its `original' cell at the declaration's syme, never at itself.")

(defvar tl-aldor-scope--fresh-counter 0
  "Counter for fresh inference type variables in the current pass.")

(defvar tl-aldor-scope--var-subst nil
  "Substitution alist for inference variables introduced by unification.")

(defun tl-aldor-scope-unresolved ()
  "Return the unresolved (NAME SRCPOS) entries recorded by the last pass."
  (copy-sequence tl-aldor-scope--unresolved))

(defun tl-aldor-scope--record-unresolved (name src)
  "Record NAME at source position SRC as unresolved.
The same name at the same position is recorded once; the Id stays
without a syme instead of being interned into a synthetic binding."
  (when (and name
             (not (memq name '(bracket case union)))
             (not (and tl-aldor-scope--unresolved-seen
                       (gethash (list name src)
                                tl-aldor-scope--unresolved-seen))))
    (when tl-aldor-scope--unresolved-seen
      (puthash (list name src) t tl-aldor-scope--unresolved-seen))
    (setq tl-aldor-scope--unresolved
          (append tl-aldor-scope--unresolved
                  (list (list name src))))))

(defun tl-aldor-scope--fricas-tree-p (tree)
  "Return non-nil when TREE contains nodes from the FriCAS header."
  (let ((found nil))
    (cl-labels
        ((walk (node)
           (when (and (consp node) (not found))
             (if (eq (car node) 'Id)
                 (let* ((src (tl-abn-id-srcpos node))
                        (name (and src (car src)))
                        (base (and name
                                   (file-name-nondirectory name))))
                   (when (or (equal base "fricas.as")
                             (equal base "fricas"))
                     (setq found t)))
               (when (listp (cdr node))
                 (dolist (child (cdr node))
                   (walk child)))))))
      (walk tree))
    found))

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

;;; Environment entries

(defun tl-aldor-scope--entry (name src type &optional kind domain exporter
                                   exporter-type original lib)
  "Return a scope entry for NAME at SRC with TYPE.
KIND is `import', `member', `def', `alias', `value' or `param'.
DOMAIN is the exporting domain, when known.  EXPORTER is the domain
that actually exports the name through an archive summary, when
known; it lets the lowering find the owner of a source-less export.
EXPORTER-TYPE is the type expression of the exporting domain (an
applied domain such as `P(Integer)' rather than only its head),
ORIGINAL is the canonical declaration syme a use site points at, and
LIB is the archive library declaring an imported export."
  (list name src type kind domain exporter exporter-type original lib))

(defun tl-aldor-scope--entry-name (entry)
  "Return ENTRY's name."
  (nth 0 entry))

(defun tl-aldor-scope--entry-src (entry)
  "Return ENTRY's definition position, or nil for an import."
  (nth 1 entry))

(defun tl-aldor-scope--entry-type (entry)
  "Return ENTRY's type, or nil."
  (nth 2 entry))

(defun tl-aldor-scope--entry-kind (entry)
  "Return ENTRY's kind."
  (nth 3 entry))

(defun tl-aldor-scope--entry-domain (entry)
  "Return the domain that exports ENTRY, or nil."
  (nth 4 entry))

(defun tl-aldor-scope--entry-exporter (entry)
  "Return the archive domain exporting ENTRY, or nil."
  (nth 5 entry))

(defun tl-aldor-scope--entry-exporter-type (entry)
  "Return the exporting domain type expression of ENTRY, or nil."
  (nth 6 entry))

(defun tl-aldor-scope--entry-original (entry)
  "Return the canonical declaration syme recorded on ENTRY, or nil."
  (nth 7 entry))

(defun tl-aldor-scope--entry-lib (entry)
  "Return the archive library recorded on ENTRY, or nil."
  (nth 8 entry))

(defun tl-aldor-scope--compact-tree (tree)
  "Replace every syme annotation in TREE with a compact snapshot.
The reference ABN keeps symes in a shared side table, so its type
expressions are small and share declaration symes through indices.
The built-in pass carries cells directly; after resolution this pass
copies types without live AST links, turns domain/category types into
their marker strings, and gives each use site an independent
`original' declaration syme.  Cycles are broken by keeping a shallow
reference when a syme is already being copied."
  (let ((syme-memo (make-hash-table :test #'eq))
        (orig-memo (make-hash-table :test #'eq))
        (type-memo (make-hash-table :test #'eq))
        (active (make-hash-table :test #'eq))
        (compacted (make-hash-table :test #'eq))
        (seen (make-hash-table :test #'eq)))
    (cl-labels
        ((append-cell (syme cell)
           (if cell
               (append syme (list cell))
             syme))
         (copy-cell-data (cell)
           (cons (car cell) (copy-tree (cdr cell))))
         (compact-syme (syme &optional original-p)
           (cond
            ((not (consp syme)) syme)
            ((gethash syme compacted) syme)
            ((gethash syme active)
             ;; A self-referential type in a declaration syme: keep a
             ;; shallow copy rather than building a cons cycle.
             (let ((shallow (list (cons 'name (tl-abn-syme-name syme)))))
               (dolist (cell (cdr syme))
                 (when (memq (car cell) '(name srcpos lib))
                   (unless (eq (car cell) 'name)
                     (setq shallow (append-cell shallow
                                                (copy-cell-data cell))))))
               shallow))
            (t
             (let* ((memo (if original-p orig-memo syme-memo))
                    (hit (gethash syme memo)))
               (or hit
                   (let ((new (list (cons 'name (tl-abn-syme-name syme))))
                         (extras nil))
                     (puthash syme new memo)
                     (puthash new t compacted)
                     (puthash syme t active)
                     (dolist (cell (cdr syme))
                       (let ((key (car cell))
                             (val (cdr cell)))
                         (cond
                          ((eq key 'name) nil)
                          ((eq key 'type)
                           (setq new (append-cell
                                      new
                                      (cons 'type (compact-type val)))))
                          ((eq key 'exporter)
                           (setq new (append-cell
                                      new
                                      (cons 'exporter
                                            (compact-exporter val)))))
                          ((memq key '(original implicit))
                           (setq new (append-cell
                                      new
                                      (cons key
                                            (compact-syme val t)))))
                          ((eq key 'srcpos)
                           (setq new (append-cell
                                      new (copy-cell-data cell))))
                          ((eq key 'lib)
                           (setq new (append-cell
                                      new (copy-cell-data cell))))
                          ((eq key 'domain)
                           (setq extras (append-cell
                                         extras
                                         (cons 'domain val))))
                          ((eq key 'bound)
                           (setq extras (append-cell
                                         extras
                                         (cons 'bound val))))
                          (t
                           (push (copy-cell-data cell) extras)))))
                     (remhash syme active)
                     (setq new (append new (nreverse extras)))
                     (setq new
                           (sort new
                                 (lambda (a b)
                                   (let ((rank '((name . 0)
                                                 (srcpos . 1)
                                                 (type . 2)
                                                 (exporter . 3)
                                                 (typeCode . 4)
                                                 (original . 5)
                                                 (implicit . 6)
                                                 (lib . 7)
                                                 (domain . 8)
                                                 (bound . 9))))
                                     (< (or (cdr (assq (car a) rank)) 10)
                                        (or (cdr (assq (car b) rank)) 10))))))
                     (puthash syme new memo)
                     (puthash new t compacted)
                     new))))))
         (compact-exporter (value)
           (cond
            ((null value) nil)
            ((tl-abn-node-p value 'Id) (compact-type value))
            ((memq (car-safe value) '(Apply Comma Declare With Add
                                      Define Label Qualify))
             (compact-type value))
            ((and (consp value)
                  (or (eq (car-safe (car value)) 'lib)
                      (assq 'lib value)))
             (copy-tree value))
            ((consp value) (compact-type value))
            (t value)))
         (compact-type (node)
           (cond
            ((not (consp node)) node)
            ((gethash node type-memo)
             (gethash node type-memo))
            ((tl-abn-node-p node 'Id)
             (let ((copy (list 'Id)))
               (dolist (cell (cdr node))
                 (if (and (consp cell) (eq (car cell) 'syme))
                     (setq copy
                           (append copy
                                   (list (cons 'syme
                                               (compact-syme
                                                (cdr cell))))))
                   (setq copy
                         (append copy (list (copy-cell-data cell))))))
               (puthash node copy type-memo)
               copy))
            (t
             (let ((copy (list (car node))))
               (puthash node copy type-memo)
               (dolist (child (cdr node))
                 (setq copy
                       (append copy
                               (list (if (consp child)
                                         (compact-type child)
                                       child)))))
               (puthash node copy type-memo)
               copy)))))
      (cl-labels ((walk (node)
                  (when (and (consp node) (not (gethash node seen)))
                    (puthash node t seen)
                    (if (tl-abn-node-p node 'Id)
                        (let ((cell (assq 'syme (cdr node))))
                          (when cell
                            (setcdr cell (compact-syme (cdr cell)))))
                      (dolist (child (cdr node))
                        (when (consp child)
                          (if (and (symbolp (car child))
                                   (memq (car child)
                                         '(name syme srcpos bound type
                                                exporter original domain
                                                state tposs implicit
                                                typeCode)))
                              nil
                            (walk child))))))))
        (walk tree)))
    tree))

(defun tl-aldor-scope--canonical-syme (name src type &optional lib)
  "Return the canonical declaration syme for NAME at SRC with TYPE.
The syme is shared by the declaration and by use sites that point
their `original' cell at it.  A source-less archive export gets a
fresh syme so overloads of one name keep distinct original signatures.
LIB, when non-nil, names the archive library declaring the export."
  (if (and src tl-aldor-scope--syme-cache)
      (let* ((key (list name src))
             (cached (gethash key tl-aldor-scope--syme-cache)))
        (or cached
            (let ((syme (list (cons 'name name)
                              (cons 'srcpos src))))
              (when type
                (setq syme (append syme (list (cons 'type type)))))
              (when lib
                (setq syme (append syme (list (cons 'lib lib)))))
              (puthash key syme tl-aldor-scope--syme-cache)
              syme)))
    (let ((syme (list (cons 'name name))))
      (when src (setq syme (append syme (list (cons 'srcpos src)))))
      (when type (setq syme (append syme (list (cons 'type type)))))
      (when lib (setq syme (append syme (list (cons 'lib lib)))))
      syme)))

(defun tl-aldor-scope--asy-entries (domain)
  "Return the archive exports of DOMAIN as scope entries."
  (mapcar (lambda (pair)
            (let* ((entry (cdr pair))
                   (owner (car pair))
                   (name (car entry))
                   (type (cddr entry))
                   (raw-type (or (tl-aldor-asy-original-type entry) type))
                   (lib (tl-aldor-asy-library-for owner name))
                   (original (tl-aldor-scope--canonical-syme
                              name nil raw-type lib)))
              (tl-aldor-scope--entry name (cadr entry) type
                                     'import owner owner
                                     (tl-abn-id owner) original lib)))
          (tl-aldor-asy-exports-with-domain domain)))

(defun tl-aldor-scope--prelude-entries ()
  "Return visible prelude/domain-name entries for this pass.
Every top-level domain, category and type declared by an installed
`.asy' summary is a type name in the prelude.  The archive summary
names the library file in which the declaration lives; the reference
ABN records that as the syme's `exporter' library cell.  A few
language names (`Integer', the `Machine' type exports, library names)
have no standalone summary and are supplied explicitly."
  (let ((seen (make-hash-table :test #'eq))
        (out nil))
    (cl-labels ((add (name lib)
                  (let ((canonical (tl-aldor-scope--canonical-name name)))
                    (when (and canonical (not (gethash canonical seen)))
                      (puthash canonical t seen)
                      (push (tl-aldor-scope--entry
                             canonical nil nil 'prelude nil nil
                             (list (cons 'lib lib)))
                            out)))))
      (dolist (decl (tl-aldor-asy-declarations))
        (let ((name (plist-get decl :name))
              (lib (plist-get decl :lib)))
          (add name lib)))
      ;; The `Machine' domain exports primitive type names that the
      ;; language treats as prelude types in signatures even though
      ;; they have no top-level summary of their own.
      (dolist (name '(SInt BInt Word Char Bool Nil Arr XByte HInt
                      SFlo DFlo Ptr Rec))
        (add name (if tl-aldor-asy--fricas-p "minimach.ao" "sal_lang.ao")))
      (dolist (pair (if tl-aldor-asy--fricas-p
                        '((Integer . "axextend.ao")
                          (SingleInteger . "axextend.ao")
                          (Float . "axlit.ao")
                          (SingleFloat . "axlit.ao")
                          (DoubleFloat . "axlit.ao")
                          (Complex . "COMPCAT.ao")
                          (AldorLib . "sal_aldor.ao")
                          (FriCASLib . "fricas.ao"))
                      '((Integer . "sal_int.ao")
                        (SingleInteger . "sal_int.ao")
                        (Float . "sal_float.ao")
                        (SingleFloat . "sal_sfloat.ao")
                        (DoubleFloat . "sal_dfloat.ao")
                        (Complex . "sal_complex.ao")
                        (AldorLib . "sal_aldor.ao")
                        (FriCASLib . "fricas.ao"))))
        (add (car pair) (cdr pair)))
      ;; The FriCAS algebra directory carries no `.asy' summaries, but
      ;; the reference compiler still exposes every name in its shared
      ;; library table as a prelude type.  Fill those in when no
      ;; installed summary supplied them (OutputForm, Fraction, Table).
      (when tl-aldor-asy--fricas-p
        (dolist (pair tl-aldor-asy--fricas-libraries)
          (add (car pair) (cdr pair)))))
    (nreverse out)))

(defun tl-aldor-scope--resolve-type-instance (type env globals)
  "Resolve aliases and the self type `%' inside TYPE under ENV and GLOBALS.
A `Declare' wrapper is preserved: it carries a field or parameter name
that a Record or Union type needs for field projection."
  (cond
   ((tl-abn-node-p type 'Declare)
    (tl-abn-node 'Declare (nth 1 type)
                 (tl-aldor-scope--resolve-type-instance
                  (nth 2 type) env globals)))
   ((tl-abn-node-p type 'Comma)
    (cons 'Comma
          (mapcar (lambda (arg)
                    (tl-aldor-scope--resolve-type-instance arg env globals))
                  (cdr type))))
   (t
    (let ((type (tl-aldor-scope--resolve-alias type env globals)))
      (cond
       ((tl-abn-node-p type 'Id)
        (if (eq (tl-abn-id-name type) '%)
            (and tl-aldor-scope--self-domain
                 (tl-abn-id tl-aldor-scope--self-domain))
          type))
       ((tl-abn-node-p type 'Apply)
        (apply #'tl-abn-node 'Apply
               (tl-aldor-scope--resolve-type-instance (nth 1 type) env globals)
               (mapcar (lambda (arg)
                         (tl-aldor-scope--resolve-type-instance arg env globals))
                       (cddr type))))
       ((tl-abn-node-p type 'Declare)
        (tl-aldor-scope--resolve-type-instance type env globals))
       (t type))))))

(defun tl-aldor-scope--instantiate-asy-entries (domain target env globals)
  "Return DOMAIN's archive exports instantiated for import TARGET.
The archive summary writes `%' for the exporting domain and its own
type parameter names; an import of `D(actuals)' substitutes both, so
the visible signatures mention the actual argument types.  ENV and
GLOBALS resolve aliases and parameters in the target."
  (let* ((params (tl-aldor-scope--domain-params-for domain))
         (resolved (tl-aldor-scope--resolve-type-instance
                    target env globals))
         (args (tl-aldor-scope--type-args resolved))
         (subst (append
                 (cl-loop for param in params
                          for arg in args
                          collect (cons param arg))
                 (list (cons '% resolved)
                       (cons domain resolved))))
         ;; A domain defined in this file has no archive summary yet;
         ;; its exported declarations live in the source value instead.
         (source-entries
          (unless (tl-aldor-scope--asy-entries domain)
            (let* ((core (and tl-aldor-scope--domain-values
                              (gethash domain
                                       tl-aldor-scope--domain-values)))
                   (defs (and core
                              (tl-aldor-scope--collect-body-definitions
                               core domain))))
              (mapcar (lambda (entry)
                        (let* ((name (tl-aldor-scope--entry-name entry))
                               (src (tl-aldor-scope--entry-src entry))
                               (type (tl-aldor-scope--entry-type entry))
                               (impl (and defs
                                          (cl-find name defs
                                                   :key (lambda (d)
                                                          (tl-aldor-scope--entry-name d)))))
                               (use-src (or (and impl
                                                 (tl-aldor-scope--entry-src impl))
                                            src)))
                          (tl-aldor-scope--entry
                           name use-src type 'import domain domain
                           resolved
                           (or (tl-aldor-scope--entry-original entry)
                               (tl-aldor-scope--canonical-syme
                                name src type)))))
                      (tl-aldor-scope--domain-members domain env globals)))))
         (entries (or (tl-aldor-scope--asy-entries domain)
                      source-entries)))
    (mapcar (lambda (entry)
              (let* ((type (tl-aldor-scope--subst-type
                            (tl-aldor-scope--entry-type entry) subst))
                     (lib (tl-aldor-scope--entry-lib entry))
                     (original (or (tl-aldor-scope--entry-original entry)
                                   (tl-aldor-scope--canonical-syme
                                    (tl-aldor-scope--entry-name entry)
                                    (tl-aldor-scope--entry-src entry)
                                    (tl-aldor-scope--entry-type entry)
                                    lib)))
                     (owner (tl-aldor-scope--entry-exporter entry))
                     (same-owner-p (eq owner
                                       (tl-aldor-scope--domain-head-name
                                        target))))
                (tl-aldor-scope--entry
                 (tl-aldor-scope--entry-name entry)
                 (tl-aldor-scope--entry-src entry)
                 type
                 (tl-aldor-scope--entry-kind entry)
                 (tl-aldor-scope--entry-domain entry)
                 owner
                 (if same-owner-p
                     (or resolved
                         (tl-aldor-scope--entry-exporter-type entry))
                   (or (and owner (tl-abn-id owner))
                       resolved
                       (tl-aldor-scope--entry-exporter-type entry)))
                 original
                 lib)))
            entries)))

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

(defun tl-aldor-scope--put-syme (id syme)
  "Install SYME as Id ID's syme annotation."
  (let ((cell (assq 'syme (cdr id))))
    (if cell
        (setcdr cell syme)
      (setcdr id (cons (cons 'syme syme) (cdr id)))))
  id)

(defun tl-aldor-scope--set-syme-cell (syme key value)
  "Set SYME's KEY annotation to VALUE, or remove the cell when VALUE is nil.
Return the possibly extended SYME."
  (let ((cell (assq key syme)))
    (cond
     ((and value cell) (setcdr cell value) syme)
     (value (append syme (list (cons key value))))
     (cell (delq cell syme))
     (t syme))))

(defun tl-aldor-scope--annotate (id entry)
  "Annotate Id ID with the syme described by ENTRY.
ENTRY has the shape `tl-aldor-scope--entry' returns.  A syme that
already carries a type is overwritten when ENTRY supplies one, because
the selected overload is more precise than an earlier tentative lookup;
other syme cells are preserved.  A use site also receives `exporter'
and `original' links when the entry names an owning domain or a
declaration, matching the reference ABN's syme graph."
  (when (tl-abn-node-p id 'Id)
    (let* ((id-src (tl-abn-id-srcpos id))
           (entry-src (and entry (tl-aldor-scope--entry-src entry)))
           (definition-p (and entry entry-src id-src
                              (equal entry-src id-src)))
           (name (and entry (tl-aldor-scope--entry-name entry)))
           (raw-type (and entry (tl-aldor-scope--entry-type entry)))
           (kind (and entry (tl-aldor-scope--entry-kind entry)))
           ;; A domain or category value's static type is the reference
           ;; ABN's marker string rather than its inline with/add body.
           (marker (cond
                    ((and raw-type
                          (memq kind '(def member))
                          (or (tl-abn-node-p raw-type 'With)
                              (tl-abn-node-p raw-type 'Add)
                              (tl-abn-node-p raw-type 'Extend)))
                     "-- Domain --")
                    ((and raw-type
                          (memq kind '(def member))
                          (eq (tl-aldor-scope--type-head-name raw-type)
                              'Category))
                     "-- Category --")))
           (type (or marker
                     (and raw-type
                          (not (tl-aldor-scope--contains-node-p
                                raw-type id))
                          raw-type)))
           (src entry-src)
           (domain (and entry (tl-aldor-scope--entry-exporter entry)))
           (link-exporter
            (and entry (not definition-p)
                 (memq kind '(import prelude))
                 (or (tl-aldor-scope--entry-exporter-type entry)
                     (and (tl-aldor-scope--entry-domain entry)
                          (tl-abn-id
                           (tl-aldor-scope--entry-domain entry)))
                     (and (tl-aldor-scope--entry-exporter entry)
                          (tl-abn-id
                           (tl-aldor-scope--entry-exporter entry))))))
           (original
            (and entry (not definition-p)
                 (eq kind 'import)
                 (or (tl-aldor-scope--entry-original entry)
                     (and name
                          (tl-aldor-scope--canonical-syme
                           name entry-src type)))))
           (syme
            (cond
             ((and definition-p original) original)
             (definition-p
              (or (and name src tl-aldor-scope--syme-cache
                       (gethash (list name src)
                                tl-aldor-scope--syme-cache))
                  (list (cons 'name (tl-abn-id-name id)))))
             (t (or (tl-abn-id-syme id)
                    (list (cons 'name (tl-abn-id-name id))))))))
      (unless (assq 'name syme)
        (push (cons 'name (tl-abn-id-name id)) syme))
      (setq syme (tl-aldor-scope--set-syme-cell syme 'srcpos src))
      ;; The exporter cell describes the entry now selected; a stale
      ;; exporter from a tentative earlier annotation would misdirect
      ;; the lowerer to this file's definition instead of the import.
      (setq syme (tl-aldor-scope--set-syme-cell
                  syme 'domain
                  (and domain type domain)))
      (setq syme (tl-aldor-scope--set-syme-cell
                  syme 'exporter link-exporter))
      (setq syme (tl-aldor-scope--set-syme-cell
                  syme 'original original))
      (when (and entry (not (memq kind '(prelude self))) (null type))
        (unless (assq 'bound syme)
          (setq syme (append syme (list (cons 'bound t))))))
      (when type
        (setq syme (tl-aldor-scope--set-syme-cell syme 'type type)))
      (when (and definition-p name src tl-aldor-scope--syme-cache)
        (puthash (list name src) syme tl-aldor-scope--syme-cache))
      (tl-aldor-scope--put-syme id syme)))
  id)

(defun tl-aldor-scope--type-core (node)
  "Strip Lambda and Label wrappers from type-level value NODE.
A parameterized domain is parsed as a Lambda whose body is the
labelled `Add'/`With' value; the scope pass needs that inner block."
  (let ((n node))
    (while (memq (car-safe n) '(Lambda Label))
      (setq n (if (eq (car n) 'Lambda)
                  (car (last (cdr n)))
                (nth 2 n))))
    n))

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

;;; Types

(defun tl-aldor-scope--domain-head-name (domain)
  "Return the domain name DOMAIN denotes, or nil.
A qualified or applied domain is reduced to its head name."
  (while (memq (car-safe domain) '(Qualify RestrictTo PretendTo))
    (setq domain (nth 1 domain)))
  (cond
   ((tl-abn-node-p domain 'Id) (tl-abn-id-name domain))
   ((tl-abn-node-p domain 'Apply)
    (let ((head (nth 1 domain)))
      (and (tl-abn-node-p head 'Id) (tl-abn-id-name head))))))

(defun tl-aldor-scope--import-domain (node)
  "Return the first domain named by the import NODE, or nil.
`import from D' keeps D in the second child."
  (and (eq (car-safe node) 'Import)
       (tl-aldor-scope--domain-head-name (nth 2 node))))

(defun tl-aldor-scope--import-targets (node env globals)
  "Return the resolved target types named by the import NODE.
`import from A, B' parses as one import with a `Comma' child; each
target is followed through local type aliases in ENV and GLOBALS."
  (when (eq (car-safe node) 'Import)
    (let* ((domain (nth 2 node))
           (targets (if (tl-abn-node-p domain 'Comma)
                        (cdr domain)
                      (list domain))))
      (delq nil
            (mapcar (lambda (target)
                      (tl-aldor-scope--resolve-alias target env globals))
                    targets)))))

(defun tl-aldor-scope--import-domains (node env globals)
  "Return every domain name named by the import NODE.
`import from A, B' parses as one import with a `Comma' child; each
domain's archive summary must contribute its exports.  A target that
names a local type alias (`import from Rep' where `Rep ==
PackedPrimitiveArray Ch') is followed to the aliased domain through
ENV and GLOBALS."
  (delq nil
        (mapcar #'tl-aldor-scope--domain-head-name
                (tl-aldor-scope--import-targets node env globals))))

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

(defun tl-aldor-scope--result-node (node)
  "Return the expression NODE's value is produced by.
Blocks, labels and `where' expressions pass their value through to a
final child; a type noted on the wrapper also belongs to that child."
  (while (and (consp node)
              (memq (car node) '(Sequence Label Where)))
    (setq node
          (pcase (car node)
            ('Sequence
             (let (last)
               (dolist (child (cdr node))
                 (unless (tl-abn-node-p child 'Nothing)
                   (setq last child)))
               last))
            ((or 'Label 'Where) (nth 2 node)))))
  node)

(defun tl-aldor-scope--note-type (node type)
  "Record TYPE as the inferred type of NODE.
The lowering reads this on expressions that are not Ids (a lambda, an
application result, a block), the way `-Fabn' keeps a static type for
them.  A block's type also applies to the expression producing its
value, so a bracket in return position sees the declared aggregate."
  (when (and tl-aldor-scope--node-types (consp node) type)
    (puthash node type tl-aldor-scope--node-types)
    (let ((result (tl-aldor-scope--result-node node)))
      (when (and (consp result) (not (eq result node)))
        (puthash result type tl-aldor-scope--node-types))))
  node)

(defun tl-aldor-scope--resolve-alias (type env globals)
  "Follow local type aliases in TYPE using ENV and GLOBALS.
Only entries of kind `alias' are followed, so an ordinary domain
name is not expanded into its inline `with'/`add' body.  An alias
whose canonical name is also a local variable can be shadowed in the
name lookup; the type Id itself still carries the alias syme, so its
attached type is followed as a fallback."
  (let ((n 0) done)
    (while (and (not done) (< n 8))
      (setq type (tl-aldor-scope--unwrap type))
      (if (tl-abn-node-p type 'Id)
          (let* ((name (tl-abn-id-name type))
                 (entry (and name
                             (cl-find-if
                              (lambda (candidate)
                                (eq (tl-aldor-scope--entry-kind candidate)
                                    'alias))
                              (tl-aldor-scope--candidate-entries
                               name env globals))))
                 (syme (tl-abn-id-syme type))
                 (attached (and syme (cdr (assq 'type syme))))
                 ;; A type name such as `SFlo: Type' is annotated with
                 ;; the kind `Type', not with an alias target; following
                 ;; that attached type would lose the alias's meaning.
                 (attached (and (consp attached)
                                (not (eq (car attached) 'Nothing))
                                (not (and (tl-abn-node-p attached 'Id)
                                          (eq (tl-abn-id-name attached)
                                              'Type)))
                                attached))
                 (next (or (and entry (tl-aldor-scope--entry-type entry))
                           attached)))
            (if (and next (not (equal next type)))
                (setq type next n (1+ n))
              (setq done t)))
        (setq done t)))
    type))

(defun tl-aldor-scope--type-head-name (type)
  "Return the head name of TYPE, resolving `%' to the current domain."
  (let ((type (tl-aldor-scope--unwrap type)))
    (cond
     ((tl-abn-node-p type 'Id)
      (let ((name (tl-abn-id-name type)))
        (if (eq name '%) tl-aldor-scope--self-domain name)))
     ((tl-abn-node-p type 'Apply)
      (tl-aldor-scope--domain-head-name type))
     (t nil))))

(defun tl-aldor-scope--type-args (type)
  "Return the argument nodes of an applied TYPE, or nil."
  (let ((type (tl-aldor-scope--unwrap type)))
    (when (tl-abn-node-p type 'Apply)
      (cddr type))))

(defun tl-aldor-scope--enum-declares (type)
  "Return the Declare nodes naming constants of Enumeration TYPE."
  (let ((type (tl-aldor-scope--unwrap type)))
    (when (and (tl-abn-node-p type 'Apply)
               (eq (tl-aldor-scope--type-head-name type) 'Enumeration))
      (cl-loop for arg in (cddr type)
               append
               (cond
                ((tl-abn-node-p arg 'Declare) (list arg))
                ((tl-abn-node-p arg 'Comma)
                 (cl-remove-if-not (lambda (item)
                                     (tl-abn-node-p item 'Declare))
                                   (cdr arg))))))))

(defun tl-aldor-scope--enum-literal-name (type)
  "Return the single enumerator name of Enumeration TYPE, or nil."
  (let ((decls (tl-aldor-scope--enum-declares type)))
    (when (= (length decls) 1)
      (let ((id (nth 1 (car decls))))
        (and (tl-abn-node-p id 'Id) (tl-abn-id-name id))))))

(defun tl-aldor-scope--enum-const-entries (type)
  "Return value entries for the enumerators declared in Enumeration TYPE.
Inside the scope of `'_foo'', the name `foo' denotes a value whose type
is that enumeration type: `/: ('_or', List Boolean)' contributes both
the overload parameter type and the constant `or'."
  (let (out)
    (dolist (decl (tl-aldor-scope--enum-declares type))
      (let ((id (nth 1 decl)))
        (when (and (tl-abn-node-p id 'Id) (tl-abn-id-name id))
          (push (tl-aldor-scope--entry (tl-abn-id-name id) nil type
                                       'value nil nil)
                out))))
    (nreverse out)))

(defun tl-aldor-scope--type-enum-entries (type)
  "Return enumerator entries declared anywhere inside type tree TYPE."
  (let (out)
    (cl-labels
        ((walk (n)
           (when (and (consp n) (symbolp (car n))
                      (not (memq (car n)
                                 '(name srcpos syme bound type domain
                                   orig typeCode))))
             (when (eq (car n) 'Apply)
               (dolist (entry (tl-aldor-scope--enum-const-entries n))
                 (push entry out)))
             (unless (eq (car n) 'Id)
               (dolist (child (cdr n))
                 (when (consp child)
                   (walk child)))))))
      (walk type))
    (nreverse out)))

(defun tl-aldor-scope--arrow-p (type)
  "Return non-nil when TYPE is an arrow application."
  (let ((type (tl-aldor-scope--unwrap type)))
    (and (tl-abn-node-p type 'Apply)
         (memq (tl-aldor-scope--id-name (nth 1 type)) '(-> +->)))))

(defun tl-aldor-scope--arrow-head-p (type)
  "Return non-nil when TYPE is an arrow application."
  (tl-aldor-scope--arrow-p type))

(defun tl-aldor-scope--param-type (param)
  "Return the type node of arrow parameter PARAM."
  (cond
   ((tl-abn-node-p param 'Declare) (nth 2 param))
   (t param)))

(defun tl-aldor-scope--param-types (params)
  "Return the parameter type nodes of an arrow's PARAMS child."
  (cond
   ((or (null params) (tl-abn-node-p params 'Nothing)) nil)
   ((tl-abn-node-p params 'Comma)
    (mapcar #'tl-aldor-scope--param-type (cdr params)))
   ((tl-abn-node-p params 'Declare)
    (list (nth 2 params)))
   ((tl-abn-node-p params 'Sequence)
    (mapcar #'tl-aldor-scope--param-type (cdr params)))
   (t (list params))))

(defun tl-aldor-scope--arrow-chain (type)
  "Return (PARAM-TYPES . RESULT) for arrow TYPE, flattening currying."
  (let ((type (tl-aldor-scope--unwrap type))
        (params nil)
        (arrow-p nil))
    (while (tl-aldor-scope--arrow-p type)
      (setq arrow-p t
            params (append params
                           (tl-aldor-scope--param-types (nth 2 type)))
            type (tl-aldor-scope--unwrap (nth 3 type))))
    (when arrow-p
      (cons params type))))

(defun tl-aldor-scope--make-arrow (params result)
  "Return an arrow type from PARAMS list and RESULT."
  (let ((pnode (cond ((null params) (list 'Nothing))
                     ((null (cdr params)) (car params))
                     (t (cons 'Comma params)))))
    (tl-abn-node 'Apply (tl-abn-id '->) pnode result)))

(defun tl-aldor-scope--subst-type (type subst &optional seen)
  "Return TYPE with names in SUBST replaced by their types.
Substitution is transitive and terminates on cyclic aliases by
tracking the variable names already dereferenced in SEEN."
  (cond
   ((null type) nil)
   ((tl-abn-node-p type 'Id)
    (let ((name (tl-abn-id-name type)))
      (if (and name (not (memq name seen)))
          (let ((cell (assq name subst)))
            (if cell
                (let ((value (cdr cell)))
                  (if (and (tl-abn-node-p value 'Id)
                           (eq (tl-abn-id-name value) name))
                      type
                    (tl-aldor-scope--subst-type
                     value subst (cons name seen))))
              type))
        type)))
   ((tl-abn-node-p type 'Apply)
    (let ((head (tl-aldor-scope--subst-type (nth 1 type) subst seen)))
      (apply #'tl-abn-node 'Apply head
             (mapcar (lambda (arg)
                       (tl-aldor-scope--subst-type arg subst seen))
                     (cddr type)))))
   ((tl-abn-node-p type 'Declare)
    (tl-abn-node 'Declare (nth 1 type)
                 (tl-aldor-scope--subst-type (nth 2 type) subst seen)))
   ((tl-abn-node-p type 'Comma)
    (cons 'Comma
          (mapcar (lambda (arg)
                    (tl-aldor-scope--subst-type arg subst seen))
                  (cdr type))))
   (t type)))

(defun tl-aldor-scope--domain-params-for (name)
  "Return the type parameter names of domain NAME."
  (and name
       (or (and tl-aldor-scope--domain-params
                (gethash name tl-aldor-scope--domain-params))
           (tl-aldor-asy-domain-params name))))

(defun tl-aldor-scope--type-variable-p (name entry)
  "Return non-nil when symbol NAME is a type variable for ENTRY.
A domain summary's parameter names are variables, and fresh inference
variables have a leading `?'."
  (and name
       (or (let ((text (symbol-name name)))
             (and (> (length text) 0) (eq (aref text 0) ??)))
           (and entry
                (member name (tl-aldor-scope--entry-params entry))))))

(defun tl-aldor-scope--fresh-type-variable ()
  "Return a fresh type-variable Id node."
  (setq tl-aldor-scope--fresh-counter
        (1+ tl-aldor-scope--fresh-counter))
  (tl-abn-id (intern (format "?%d" tl-aldor-scope--fresh-counter))))

(defconst tl-aldor-scope--instantiated-type-key
  'tl-aldor-scope--instantiated-type
  "Substitution key holding the freshly instantiated entry type.")

(defconst tl-aldor-scope--instantiated-vars-key
  'tl-aldor-scope--instantiated-vars
  "Substitution key mapping fresh inference variables back to parameters.")

(defun tl-aldor-scope--instantiate-entry-scheme (entry)
  "Return (TYPE . BACKMAP) for ENTRY with fresh inference variables.
TYPE is ENTRY's type with each domain type parameter replaced by a
fresh type variable; BACKMAP maps the fresh variable names back to the
original parameter names so an unsolved generic result keeps its
written parameter.  Each use site gets independent variables."
  (let* ((type (tl-aldor-scope--entry-type entry))
         (params (tl-aldor-scope--entry-params entry))
         (pairs nil))
    (if (and type params)
        (let ((subst nil))
          (dolist (param params)
            (let* ((fresh (tl-aldor-scope--fresh-type-variable))
                   (fresh-name (tl-abn-id-name fresh)))
              (push (cons fresh-name param) pairs)
              (push (cons param fresh) subst)))
          (cons (tl-aldor-scope--subst-type type (nreverse subst))
                (nreverse pairs)))
      (cons type nil))))

(defun tl-aldor-scope--selected-type (entry subst)
  "Return selected ENTRY's type after applying SUBST.
The type is the freshly instantiated scheme recorded in SUBST when
present, so variables introduced at this call site are substituted.
Any still-unsolved instantiated variable is shown under its original
written parameter name."
  (let* ((instantiated
          (cdr (assq tl-aldor-scope--instantiated-type-key subst)))
         (backmap
          (cdr (assq tl-aldor-scope--instantiated-vars-key subst)))
         (type (tl-aldor-scope--subst-type
                (or instantiated (tl-aldor-scope--entry-type entry))
                subst)))
    (if backmap
        (cl-labels ((restore (node)
                      (cond
                       ((tl-abn-node-p node 'Id)
                        (let ((cell (assq (tl-abn-id-name node) backmap)))
                          (if cell (tl-abn-id (cdr cell)) node)))
                       ((tl-abn-node-p node 'Apply)
                        (apply #'tl-abn-node 'Apply
                               (restore (nth 1 node))
                               (mapcar #'restore (cddr node))))
                       ((tl-abn-node-p node 'Declare)
                        (tl-abn-node 'Declare (nth 1 node)
                                     (restore (nth 2 node))))
                       ((tl-abn-node-p node 'Comma)
                        (cons 'Comma (mapcar #'restore (cdr node))))
                       (t node))))
          (restore type))
      type)))

(defun tl-aldor-scope--type-occurs-p (name type subst)
  "Return non-nil when variable NAME occurs in TYPE under SUBST."
  (cl-labels
      ((occurs (ty vars)
         (let ((ty (tl-aldor-scope--unwrap ty)))
           (cond
            ((null ty) nil)
            ((tl-abn-node-p ty 'Id)
             (let ((n (tl-abn-id-name ty)))
               (cond
                ((eq n name) t)
                ((or (not n) (memq n vars)) nil)
                (t
                 (let ((cell (assq n subst)))
                   (and cell
                        (occurs (cdr cell) (cons n vars))))))))
            ((tl-abn-node-p ty 'Apply)
             (or (occurs (nth 1 ty) vars)
                 (cl-some (lambda (arg) (occurs arg vars))
                          (cddr ty))))
            ((tl-abn-node-p ty 'Declare)
             (occurs (nth 2 ty) vars))
            ((tl-abn-node-p ty 'Comma)
             (cl-some (lambda (arg) (occurs arg vars)) (cdr ty)))
            (t nil)))))
    (occurs type nil)))

(defun tl-aldor-scope--unify-types (param actual entry subst &optional lenient)
  "Unify type PARAM with type ACTUAL, extending SUBST.
ENTRY supplies the exporting domain's type-parameter names.  The
result is the updated substitution alist, or nil when the two types
cannot be unified or a variable would occur inside its own solution.
With LENIENT non-nil a mismatch between two distinct concrete types
is ignored (for overload scoring, where a conversion may apply), but
a conflict involving an already-bound variable still fails."
  (let ((subst (copy-sequence subst)))
    (cl-labels
        ((bind-variable (name value)
           (let ((cell (assq name subst)))
             (if cell
                 (let ((unified
                        (tl-aldor-scope--unify-types
                         (cdr cell) value entry subst t)))
                   (if unified
                       (progn (setq subst unified) t)
                     (throw 'tl-unify-fail nil)))
               (cond
                ((and (tl-abn-node-p value 'Id)
                      (eq (tl-abn-id-name value) name))
                 t)
                ((tl-aldor-scope--type-occurs-p name value subst)
                 (throw 'tl-unify-fail nil))
                (t
                 (setq subst (cons (cons name value) subst))
                 t)))))
         (unify (a b)
           (setq a (tl-aldor-scope--unwrap a)
                 b (tl-aldor-scope--unwrap b))
           (cond
            ((and (null a) (null b)) t)
            ((or (null a) (null b))
             (if lenient nil (throw 'tl-unify-fail nil)))
            ((and (tl-abn-node-p a 'Id)
                  (tl-aldor-scope--type-variable-p
                   (tl-abn-id-name a) entry))
             (bind-variable (tl-abn-id-name a) b))
            ((and (tl-abn-node-p b 'Id)
                  (tl-aldor-scope--type-variable-p
                   (tl-abn-id-name b) entry))
             (bind-variable (tl-abn-id-name b) a))
            ((and (tl-abn-node-p a 'Id) (tl-abn-node-p b 'Id))
             (or (eq (tl-abn-id-name a) (tl-abn-id-name b))
                 (if lenient nil (throw 'tl-unify-fail nil))))
            ((and (tl-abn-node-p a 'Apply) (tl-abn-node-p b 'Apply))
             (if (or (/= (length (cddr a)) (length (cddr b)))
                     (not (unify (nth 1 a) (nth 1 b))))
                 (if lenient nil (throw 'tl-unify-fail nil))
               (let ((ok t))
                 (cl-loop for x in (cddr a)
                          for y in (cddr b)
                          do (unless (unify x y) (setq ok nil)))
                 (if ok t (if lenient nil (throw 'tl-unify-fail nil))))))
            ((and (tl-abn-node-p a 'Comma) (tl-abn-node-p b 'Comma))
             (if (/= (length (cdr a)) (length (cdr b)))
                 (if lenient nil (throw 'tl-unify-fail nil))
               (let ((ok t))
                 (cl-loop for x in (cdr a)
                          for y in (cdr b)
                          do (unless (unify x y) (setq ok nil)))
                 (if ok t (if lenient nil (throw 'tl-unify-fail nil))))))
            ((and (tl-abn-node-p a 'Declare)
                  (tl-abn-node-p b 'Declare))
             (unify (nth 2 a) (nth 2 b)))
            (t (if lenient nil (throw 'tl-unify-fail nil))))))
      (catch 'tl-unify-fail
        (let ((ok (unify param actual)))
          (when (or ok (not lenient))
            (unless ok (throw 'tl-unify-fail nil))
            subst))))))

(defun tl-aldor-scope--entry-params (entry)
  "Return the type parameter names of ENTRY's exporting domain."
  (tl-aldor-scope--domain-params-for
   (or (tl-aldor-scope--entry-domain entry)
       tl-aldor-scope--self-domain)))

(defun tl-aldor-scope--type-equal-p (a b)
  "Return non-nil when type nodes A and B are structurally equivalent.
Annotations such as symes and positions are ignored, and a `Declare'
wrapper compares by its declared type."
  (setq a (tl-aldor-scope--unwrap a)
        b (tl-aldor-scope--unwrap b))
  (cond
   ((and (null a) (null b)) t)
   ((or (null a) (null b)) nil)
   ((and (tl-abn-node-p a 'Id) (tl-abn-node-p b 'Id))
    (eq (tl-abn-id-name a) (tl-abn-id-name b)))
   ((and (tl-abn-node-p a 'Comma) (tl-abn-node-p b 'Comma))
    (and (= (length (cdr a)) (length (cdr b)))
         (cl-loop for x in (cdr a)
                  for y in (cdr b)
                  always (tl-aldor-scope--type-equal-p x y))))
   ((and (tl-abn-node-p a 'Apply) (tl-abn-node-p b 'Apply))
    (and (= (length (cddr a)) (length (cddr b)))
         (tl-aldor-scope--type-equal-p (nth 1 a) (nth 1 b))
         (cl-loop for x in (cddr a)
                  for y in (cddr b)
                  always (tl-aldor-scope--type-equal-p x y))))
   (t (equal a b))))

(defun tl-aldor-scope--type-mentions-variable-p (type entry)
  "Return non-nil when TYPE mentions a variable parameter of ENTRY."
  (setq type (tl-aldor-scope--unwrap type))
  (cond
   ((null type) nil)
   ((tl-abn-node-p type 'Id)
    (tl-aldor-scope--type-variable-p (tl-abn-id-name type) entry))
   ((tl-abn-node-p type 'Apply)
    (or (tl-aldor-scope--type-mentions-variable-p (nth 1 type) entry)
        (cl-some (lambda (arg)
                   (tl-aldor-scope--type-mentions-variable-p arg entry))
                 (cddr type))))
   ((tl-abn-node-p type 'Declare)
    (tl-aldor-scope--type-mentions-variable-p (nth 2 type) entry))
   ((tl-abn-node-p type 'Comma)
    (cl-some (lambda (arg)
               (tl-aldor-scope--type-mentions-variable-p arg entry))
             (cdr type)))
   (t nil)))

(defun tl-aldor-scope--bind-domain-params (actual entry subst)
  "Bind ENTRY's instantiated type parameters from applied domain ACTUAL.
An archive export writes the bare exporting domain as its receiver type,
so matching it against an applied instance such as `FnLStream Token'
must still solve the entry's type variable `T' to `Token'.
Return the extended SUBST, or the symbol `tl-aldor-scope--match-fail'
when the domain parameters contradict SUBST."
  (if (and (tl-abn-node-p actual 'Apply)
           (let ((head (nth 1 actual)))
             (and (tl-abn-node-p head 'Id)
                  (eq (tl-aldor-id-name-safe head)
                      (tl-aldor-scope--type-head-name actual)))))
      (let* ((backmap
              (cdr (assq tl-aldor-scope--instantiated-vars-key subst)))
             (params (tl-aldor-scope--entry-params entry))
             (args (cddr actual)))
        (if (and backmap params (= (length args) (length params)))
            (let ((work subst)
                  (ok t))
              (cl-loop for param in params
                       for arg in args
                       for fresh = (car (rassq param backmap))
                       do (when fresh
                            (let ((unified
                                   (tl-aldor-scope--unify-types
                                    (tl-abn-id fresh) arg nil work)))
                              (if unified
                                  (setq work unified)
                                (setq ok nil)))))
              (if ok work 'tl-aldor-scope--match-fail))
          subst))
    subst))

(defun tl-aldor-scope--match-score (param actual entry subst)
  "Return (SCORE . SUBST) matching PARAM to ACTUAL for ENTRY.
A type parameter is a variable solved by unification; `%' names
ENTRY's own domain and does not match another domain's value, so an
imported overload on the actual type can beat a same-named local
method.  Other non-matching concrete types are still compatible at a
low score so a conversion such as Boolean-to-DoubleFloat can reach its
overload.  SUBST is extended with the bindings this match induces.
Matching is recursive, so `Cross((T,R) -> R, R)' and
`Cross((R,T) -> R, R)' do not tie for the same actual argument."
  (catch 'tl-aldor-scope--match-fail
    (let* ((param (tl-aldor-scope--unwrap param))
           (actual (tl-aldor-scope--unwrap actual))
           (param-pct (and (tl-abn-node-p param 'Id)
                           (eq (tl-abn-id-name param) '%)))
           (ph (tl-aldor-scope--type-head-name param))
           (ah (tl-aldor-scope--type-head-name actual))
           (domain (or (tl-aldor-scope--entry-domain entry)
                       tl-aldor-scope--self-domain)))
      (cl-flet ((submatch (p a subst)
                  (let ((matched (tl-aldor-scope--match-score
                                  p a entry subst)))
                    (unless matched
                      (throw 'tl-aldor-scope--match-fail nil))
                    matched)))
        (cond
         ((null actual) (cons 0 subst))
         ((and (tl-abn-node-p param 'Comma)
               (tl-abn-node-p actual 'Comma))
          (if (= (length (cdr param)) (length (cdr actual)))
              (let ((score 2)
                    (subst subst))
                (cl-loop for p in (cdr param)
                         for a in (cdr actual)
                         do (let ((matched (submatch p a subst)))
                              (setq score (+ score (car matched))
                                    subst (cdr matched))))
                (cons score subst))
            (cons 0 subst)))
         ((and (tl-abn-node-p param 'Comma)
               (= (length (cdr param)) 1))
          (submatch (nth 1 param) actual subst))
         ((and (tl-abn-node-p param 'Id)
               (tl-aldor-scope--type-variable-p
                (tl-abn-id-name param) entry))
          (let ((unified (tl-aldor-scope--unify-types
                          param actual nil subst)))
            (unless unified
              (throw 'tl-aldor-scope--match-fail nil))
            (cons (if (and (tl-abn-node-p param 'Id)
                           (tl-abn-node-p actual 'Id)
                           (eq (tl-abn-id-name param)
                               (tl-abn-id-name actual)))
                      2 1)
                  unified)))
         (param-pct
          (if (and domain (or (eq ah domain) (eq ah '%)))
              (let ((bound (tl-aldor-scope--bind-domain-params
                            actual entry subst)))
                (when (eq bound 'tl-aldor-scope--match-fail)
                  (throw 'tl-aldor-scope--match-fail nil))
                (cons 3 bound))
            (throw 'tl-aldor-scope--match-fail nil)))
         ((and (eq ah domain) (eq ph domain)
               (tl-abn-node-p param 'Id)
               (tl-abn-node-p actual 'Id))
          ;; A bare self-domain or concrete domain name matches exactly.
          ;; An applied type such as List T must recurse into its
          ;; arguments below.
          (cons 3 subst))
         ((eq ph 'Type) (cons 1 subst))
         ((and ph ah (eq ph ah))
          (let* ((bind-domain
                  (and (tl-abn-node-p param 'Id)
                       (tl-abn-node-p actual 'Apply)))
                 (domain-bound (and bind-domain
                                    (tl-aldor-scope--bind-domain-params
                                     actual entry subst)))
                 (subst (if bind-domain
                            (if (eq domain-bound
                                    'tl-aldor-scope--match-fail)
                                (throw 'tl-aldor-scope--match-fail nil)
                              domain-bound)
                          subst))
                 (pargs (tl-aldor-scope--type-args param))
                 (aargs (tl-aldor-scope--type-args actual))
                 (pl (and (eq ph 'Enumeration)
                          (tl-aldor-scope--enum-literal-name param)))
                 (al (and (eq ph 'Enumeration)
                          (tl-aldor-scope--enum-literal-name actual))))
            (if (and pl al)
                (cons (if (eq pl al) 4 0) subst)
              (let* ((unified (tl-aldor-scope--unify-types
                               param actual nil subst t))
                     (subst (or unified subst))
                     (score (+ 3 (if (and pargs aargs) 1 0))))
                (if (and pargs aargs (= (length pargs) (length aargs)))
                    (progn
                      (cl-loop for p in pargs
                               for a in aargs
                               do (let ((matched (submatch p a subst)))
                                    (setq score (+ score (car matched))
                                          subst (cdr matched))))
                      (cons score subst))
                  (cons score subst))))))
         (t (cons 0 subst)))))))

(defun tl-aldor-scope--candidate-score (entry arg-types expected)
  "Return (SCORE . SUBST) for ENTRY applied to ARG-TYPES, or nil.
EXPECTED, when present, is the result type the caller expects.  The
entry's polymorphic type is instantiated with fresh inference variables
for this call, arguments are unified left to right, and the result is
unified with EXPECTED so a later result type can determine parameter
types (bidirectional inference)."
  (let* ((scheme (tl-aldor-scope--instantiate-entry-scheme entry))
         (instantiated (car scheme))
         (backmap (cdr scheme))
         (chain (tl-aldor-scope--arrow-chain instantiated))
         (params (car chain))
         (result (cdr chain))
         (n (length arg-types)))
    (when (and chain (<= n (length params)))
      (catch 'tl-aldor-scope--match-fail
        (let ((subst (list (cons tl-aldor-scope--instantiated-type-key
                                 instantiated)
                           (cons tl-aldor-scope--instantiated-vars-key
                                 backmap)))
              (score (if (= n (length params)) 1 0)))
          (cl-loop for param in params
                   for actual in arg-types
                   do (let ((matched (tl-aldor-scope--match-score
                                      param actual entry subst)))
                        (unless matched
                          (throw 'tl-aldor-scope--match-fail nil))
                        (setq score (+ score (car matched))
                              subst (cdr matched))))
          ;; Unify the (partially instantiated) result with the expected
          ;; type.  A concrete conflict is only a score penalty, never a
          ;; hard overload failure, because a conversion may apply.
          (let ((unified (and expected result
                              (tl-aldor-scope--unify-types
                               result expected nil subst t))))
            (when unified
              (setq subst unified)))
          (let* ((expected-head (and expected
                                     (tl-aldor-scope--type-head-name expected)))
                 (result-head (tl-aldor-scope--type-head-name
                               (tl-aldor-scope--subst-type result subst)))
                 (union-match
                  (and expected-head result-head
                       (memq expected-head '(Union Record))
                       (let ((args (tl-aldor-scope--type-args expected)))
                         (cl-some
                          (lambda (arg)
                            (and (tl-abn-node-p arg 'Declare)
                                 (eq (tl-aldor-scope--type-head-name
                                      (nth 2 arg))
                                     result-head)))
                          args)))))
            (when (and expected-head result-head
                       (or (eq expected-head result-head)
                           union-match))
              (setq score (+ score 2))))
          (cons score subst))))))

(defun tl-aldor-scope--select-candidate (entries arg-types expected)
  "Return (ENTRY . SUBST) for the best of ENTRIES, or nil.
ARG-TYPES are the call's actual argument types and EXPECTED is the
expected result type, when known.  Ties keep the first entry, which is
the innermost binding."
  (let ((best nil) (best-score -1))
    (dolist (entry entries)
      (let ((candidate (tl-aldor-scope--candidate-score
                        entry arg-types expected)))
        (when (and candidate (> (car candidate) best-score))
          (setq best (cons entry (cdr candidate))
                best-score (car candidate)))))
    best))

(defun tl-aldor-scope--value-entry (entries expected)
  "Return the entry of ENTRIES that best matches EXPECTED as a value."
  (let ((expected-head (and expected
                            (tl-aldor-scope--type-head-name expected))))
    (or (and expected-head
             (cl-find-if
              (lambda (entry)
                (eq (tl-aldor-scope--type-head-name
                     (tl-aldor-scope--entry-type entry))
                    expected-head))
              entries))
        (car entries))))

(defvar tl-aldor-scope--entry-cache nil
  "Cache from environment/global lists to name-indexed entry tables.")

(defun tl-aldor-scope--index-entries (entries)
  "Return an eq hash table mapping names to their ENTRIES in order."
  (let ((table (make-hash-table :test #'eq)))
    (dolist (entry entries)
      (when (and (consp entry) (car entry))
        (puthash (car entry)
                 (cons entry (gethash (car entry) table))
                 table)))
    (maphash (lambda (name list)
               (puthash name (nreverse list) table))
             table)
    table))

(defun tl-aldor-scope--cached-tables (env globals)
  "Return the name tables for ENV and GLOBALS, building them once."
  (let ((cache (or tl-aldor-scope--entry-cache
                   (setq tl-aldor-scope--entry-cache
                         (make-hash-table :test #'eq)))))
    (let* ((by-globals (or (gethash env cache)
                           (let ((h (make-hash-table :test #'eq)))
                             (puthash env h cache)
                             h)))
           (pair (gethash globals by-globals)))
      (or pair
          (let ((built (cons (tl-aldor-scope--index-entries env)
                             (tl-aldor-scope--index-entries globals))))
            (puthash globals built by-globals)
            built)))))

(defun tl-aldor-scope--candidate-entries (name env globals)
  "Return all entries named NAME visible through ENV and GLOBALS.
A local value or parameter shadows older declarations; overloaded
imports and definitions stay together for scoring."
  (when name
    (let* ((tables (tl-aldor-scope--cached-tables env globals))
           (local (gethash name (car tables)))
           (values (cl-remove-if-not
                    (lambda (entry)
                      (memq (car (nthcdr 3 entry)) '(value param)))
                    local)))
      (if values
          ;; A bound variable or parameter shadows every same-named
          ;; import/definition: `str(i)' indexes the variable, it does
          ;; not dispatch to an imported function `str'.
          values
        (append local (gethash name (cdr tables)))))))

(defun tl-aldor-scope--name-type (name env globals &optional expected)
  "Return the type bound to NAME in ENV or GLOBALS, or nil.
EXPECTED selects among overloaded entries when non-nil."
  (let ((entries (tl-aldor-scope--candidate-entries name env globals)))
    (when entries
      (tl-aldor-scope--entry-type
       (tl-aldor-scope--value-entry entries expected)))))

;;; Declarations and bindings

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

(defun tl-aldor-scope--projection-field-type (type field env globals)
  "Return the type of FIELD projected from aggregate TYPE, or nil.
TYPE is resolved through local aliases in ENV and GLOBALS.  A Record or
Union select uses the declared field name; a `Cross', tuple or
array/list selector uses the numeric field name."
  (let* ((ty (tl-aldor-scope--resolve-alias
              (or type (tl-abn-node 'Nothing)) env globals))
         (head (tl-aldor-scope--type-head-name ty))
         (numeric (and field
                       (string-match-p "\\`[0-9]+\\'" (symbol-name field))))
         (index (and numeric (string-to-number (symbol-name field)))))
    (cond
     ((null field) nil)
     ((and (memq head '(Record Union))
           (tl-abn-node-p ty 'Apply))
      (tl-aldor-scope--field-type nil ty field))
     ((and (memq head '(Cross Tuple))
           (tl-abn-node-p ty 'Apply)
           numeric)
      (let ((arg (nth (+ 2 index) ty)))
        (and arg (if (tl-abn-node-p arg 'Declare) (nth 2 arg) arg))))
     ((and (tl-abn-node-p ty 'Comma) numeric)
      (let ((arg (nth (1+ index) ty)))
        (and arg (if (tl-abn-node-p arg 'Declare) (nth 2 arg) arg))))
     ((and (memq head '(List Generator))
           (tl-abn-node-p ty 'Apply)
           numeric)
      (nth 2 ty))
     ((and (memq head '(PrimitiveArray PackedPrimitiveArray ArrayType
                         Array Vector String))
           (tl-abn-node-p ty 'Apply)
           numeric)
      (nth 2 ty))
     (t nil))))

(defun tl-aldor-scope--lambda-type (lambda body-type)
  "Return the arrow type of LAMBDA, using BODY-TYPE when it has none."
  (let ((params (nth 1 lambda))
        (rtype (nth 2 lambda)))
    (when (tl-abn-node-p rtype 'Nothing)
      (setq rtype body-type))
    (when rtype
      (tl-abn-node 'Apply (tl-abn-id '->) params rtype))))

(defun tl-aldor-scope--binding (decl &optional kind domain)
  "Return an entry for a Declare DECL, or nil.
KIND labels the entry and DOMAIN names its owner.  A present `(name)'
cell whose value is nil denotes Aldor's nil declaration and is kept."
  (when (tl-abn-node-p decl 'Declare)
    (let ((id (nth 1 decl)))
      (when (tl-abn-node-p id 'Id)
        (let ((cell (tl-abn-id-name-cell id)))
          (when cell
            (tl-aldor-scope--entry (cdr cell) (tl-abn-id-srcpos id)
                                   (nth 2 decl) kind domain)))))))

(defun tl-aldor-scope--declaration-targets (decl)
  "Return the Id targets declared by DECL, unwrapping a `Comma'."
  (when (tl-abn-node-p decl 'Declare)
    (let ((lhs (nth 1 decl)))
      (cond
       ((tl-abn-node-p lhs 'Comma)
        (delq nil
              (mapcar (lambda (item)
                        (cond
                         ((tl-abn-node-p item 'Declare) (nth 1 item))
                         ((tl-abn-node-p item 'Id) item)
                         (t nil)))
                      (cdr lhs))))
       ((tl-abn-node-p lhs 'Id) (list lhs))
       (t nil)))))

(defun tl-aldor-scope--declaration-entries (decl &optional kind domain
                                                     exporter exporter-type)
  "Return entries for every identifier declared by DECL.
DECL is a `Declare' whose left side is either one Id or a `Comma' list
of names sharing a type, as in `default cons1, cons2: %'.  KIND labels
each entry, DOMAIN names its owner, and EXPORTER/EXPORTER-TYPE name the
concrete exporting domain instance."
  (when (tl-abn-node-p decl 'Declare)
    (let ((lhs (nth 1 decl))
          (type (nth 2 decl))
          (out nil))
      (cond
       ((tl-abn-node-p lhs 'Id)
        (let ((cell (tl-abn-id-name-cell lhs)))
          (when cell
            (push (tl-aldor-scope--entry
                   (cdr cell) (tl-abn-id-srcpos lhs)
                   type kind domain exporter exporter-type)
                  out))))
       ((tl-abn-node-p lhs 'Comma)
        (dolist (item (cdr lhs))
          (let ((entry (if (tl-abn-node-p item 'Declare)
                           (car (tl-aldor-scope--declaration-entries
                                 item kind domain exporter exporter-type))
                         (let ((cell (and (tl-abn-node-p item 'Id)
                                          (tl-abn-id-name-cell item))))
                           (and cell
                                (tl-aldor-scope--entry
                                 (cdr cell) (tl-abn-id-srcpos item)
                                 type kind domain exporter exporter-type))))))
            (when entry (push entry out))))))
      (nreverse out))))

(defun tl-aldor-scope--declares (node)
  "Return the Declare nodes in NODE, flattening the wrappers they use.
An import list reaches the parser as a `With' whose within half is a
`Declare', a `Sequence' of them, or `Nothing'."
  (cond
   ((not (consp node)) nil)
   ((eq (car node) 'Declare) (list node))
   ((eq (car node) 'With) (tl-aldor-scope--declares (nth 2 node)))
   ((eq (car node) 'If)
    (append (tl-aldor-scope--declares (nth 2 node))
            (tl-aldor-scope--declares (nth 3 node))))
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

(defun tl-aldor-scope--define-binding (node &optional kind domain)
  "Return the scope entry a Define NODE introduces, or nil.
KIND labels the entry (default `def') and DOMAIN names its owner.
Besides a `Declare', a type alias (`R == Record(...)') is a Define whose
left side is a bare Id; its value expression is the aliased type."
  (let ((decl (nth 1 node)))
    (cond
     ((tl-abn-node-p decl 'Id)
      (let ((cell (tl-abn-id-name-cell decl)))
        (and cell
             (tl-aldor-scope--entry (cdr cell) (tl-abn-id-srcpos decl)
                                    (nth 2 node) 'alias domain))))
     (t (tl-aldor-scope--binding decl (or kind 'def) domain)))))

(defun tl-aldor-scope--arrow-param-decls (type)
  "Return the parameter Declare nodes of arrow TYPE, flattening currying."
  (let ((type (tl-aldor-scope--unwrap type))
        (decls nil))
    (while (tl-aldor-scope--arrow-p type)
      (let ((params (nth 2 type)))
        (cond
         ((or (null params) (tl-abn-node-p params 'Nothing)) nil)
         ((tl-abn-node-p params 'Comma)
          (setq decls (append decls (cdr params))))
         ((tl-abn-node-p params 'Declare)
          (setq decls (append decls (list params))))
         ((tl-abn-node-p params 'Sequence)
          (setq decls (append decls (cdr params))))
         (t (setq decls (append decls (list params))))))
      (setq type (tl-aldor-scope--unwrap (nth 3 type))))
    decls))

(defun tl-aldor-scope--arrow-param-names (type)
  "Return the parameter names of arrow TYPE."
  (delq nil
        (mapcar (lambda (param)
                  (and (tl-abn-node-p param 'Declare)
                       (tl-aldor-scope--id-name (nth 1 param))))
                (tl-aldor-scope--arrow-param-decls type))))

(defun tl-aldor-scope--collect (node table)
  "Add the top-level definitions of NODE to TABLE.
The table maps names to all of their overload entries.  Domain members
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
    (let ((entry (tl-aldor-scope--define-binding node 'def)))
      (when entry
        (let* ((decl (nth 1 node))
               (core (tl-aldor-scope--type-core (nth 2 node))))
          (when (tl-abn-node-p decl 'Declare)
            (let* ((type (nth 2 decl))
                   (names (tl-aldor-scope--arrow-param-names type)))
              (when (and names
                         (memq (car-safe core) '(With Add Extend)))
                (puthash (car entry) names tl-aldor-scope--domain-params))))
          (when (memq (car-safe core) '(With Add Extend))
            (puthash (car entry) core tl-aldor-scope--domain-values))))
      (if entry (cons entry table) table)))
   ((memq (car node) '(With Add Import Export Inline Extend)) table)
   (t table)))

(defun tl-aldor-scope--nothing-type-p (type)
  "Return non-nil when TYPE is the `Nothing' placeholder node."
  (or (null type)
      (and (tl-abn-node-p type 'Nothing))
      (and (tl-abn-node-p type 'Id)
           (eq (tl-abn-id-name type) 'Nothing))))

(defun tl-aldor-scope--resolve-param-decl (decl)
  "Resolve an untyped parameter DECL from the current domain defaults.
The resolved type is written into DECL, because the lowering reads the
declared parameter types directly.  Returns DECL."
  (when (and (tl-abn-node-p decl 'Declare)
             (tl-aldor-scope--nothing-type-p (nth 2 decl)))
    (let* ((id (nth 1 decl))
           (name (and (tl-abn-node-p id 'Id) (tl-abn-id-name id)))
           (default (and name
                         (cdr (assq name tl-aldor-scope--parameter-defaults))))
           (resolved (cond
                      (default (copy-tree default))
                      ((and tl-aldor-scope--self-domain
                            (not (eq tl-aldor-scope--self-domain '->)))
                       (tl-abn-id tl-aldor-scope--self-domain))
                      (t nil))))
      (when resolved
        (setcar (cddr decl) resolved))))
  decl)

(defun tl-aldor-scope--collect-param-defaults (node)
  "Return (NAME . TYPE) from `Default' declarations in domain body NODE."
  (let (out)
    (cl-labels
        ((walk (n)
           (cond
            ((not (consp n)) nil)
            ((eq (car n) 'Default)
             (dolist (decl (tl-aldor-scope--declares (nth 1 n)))
               (when (tl-abn-node-p decl 'Declare)
                 (let ((lhs (nth 1 decl))
                       (type (nth 2 decl)))
                   (if (tl-abn-node-p lhs 'Comma)
                       (dolist (id (cdr lhs))
                         (when (tl-abn-node-p id 'Id)
                           (push (cons (tl-abn-id-name id) type) out)))
                     (when (tl-abn-node-p lhs 'Id)
                       (push (cons (tl-abn-id-name lhs) type) out)))))))
            ((memq (car n) '(Add With Local))
             (walk (nth 1 n))
             (walk (nth 2 n)))
            ((eq (car n) 'Label) (walk (nth 2 n)))
            ((eq (car n) 'Sequence)
             (dolist (child (cdr n)) (walk child))))))
      (walk node))
    (nreverse out)))

(defun tl-aldor-scope--walk-type (type globals &optional local)
  "Annotate the Ids inside type expression TYPE from GLOBALS or LOCAL.
An arrow/`+->' type scopes its parameter declarations over the
remaining parameters and the result type; a `With' block scopes its
own declarations over its base and body.  Unbound names are recorded
in `tl-aldor-scope--unresolved' with their source position."
  (cond
   ((not (consp type)) type)
   ((eq (car type) 'Id)
    (let* ((name (tl-aldor-id-name-safe type))
           (entries (and name
                         (tl-aldor-scope--candidate-entries
                          name local globals))))
      (cond
       ((eq name '%)
        (tl-aldor-scope--annotate
         type (tl-aldor-scope--entry
               '% nil "-- Domain --" 'self)))
       (entries
        (tl-aldor-scope--annotate type (car entries)))
       ((and name (not (memq name '(bracket case union))))
        (tl-aldor-scope--record-unresolved
         name (tl-abn-id-srcpos type))))))
   ((eq (car type) 'Declare)
    (tl-aldor-scope--resolve-param-decl type)
    (tl-aldor-scope--walk-type (nth 2 type) globals local)
    (let* ((entry (tl-aldor-scope--binding type))
           (entries (or (and entry (list entry))
                        (tl-aldor-scope--declaration-entries type))))
      (dolist (target (tl-aldor-scope--declaration-targets type))
        (let* ((name (tl-aldor-id-name-safe target))
               (src (tl-abn-id-srcpos target))
               (selected
                (or (cl-find-if
                     (lambda (candidate)
                       (and (equal (tl-aldor-scope--entry-src candidate) src)
                            (eq (tl-aldor-scope--entry-name candidate) name)))
                     entries)
                    (and name
                         (cl-find-if
                          (lambda (candidate)
                            (and (equal (tl-aldor-scope--entry-src candidate)
                                        src)
                                 (eq (tl-aldor-scope--entry-name candidate)
                                     name)))
                          (tl-aldor-scope--candidate-entries
                           name local globals))))))
          (tl-aldor-scope--annotate
           target
           (or selected
               (and (tl-abn-id-name-cell target)
                    (tl-aldor-scope--entry
                     name src (nth 2 type) 'value
                     tl-aldor-scope--self-domain)))))))
    type)
   ((eq (car type) 'With)
    (let* ((within (nth 2 type))
           (decls (tl-aldor-scope--declares within))
           (entries
            (apply #'append
                   (mapcar (lambda (decl)
                             (tl-aldor-scope--declaration-entries
                              decl 'member tl-aldor-scope--self-domain))
                           decls)))
           (local (append entries local)))
      (tl-aldor-scope--walk-type (nth 1 type) globals local)
      (dolist (decl decls)
        (tl-aldor-scope--walk-type decl globals local))
      ;; Category bodies may carry a `Default' implementation block inside
      ;; the `with' half; its method bodies are ordinary expressions.
      (cl-labels ((extra (n)
                    (cond
                     ((not (consp n)) nil)
                     ((tl-abn-node-p n 'Declare) nil)
                     ((tl-abn-node-p n 'Sequence)
                      (dolist (child (cdr n)) (extra child)))
                     (t (tl-aldor-scope--walk n local globals)))))
        (extra within))))
   ((and (tl-abn-node-p type 'Apply)
         (let ((head (nth 1 type)))
           (and (tl-abn-node-p head 'Id)
                (memq (tl-abn-id-name head) '(-> ->*)))))
    (let ((local local))
      (tl-aldor-scope--walk-type (nth 1 type) globals local)
      (let* ((params-node (nth 2 type))
             (items (cond
                     ((tl-abn-node-p params-node 'Comma) (cdr params-node))
                     ((tl-abn-node-p params-node 'Nothing) nil)
                     (t (list params-node))))
             (result (car (last (cdr type)))))
        (dolist (param items)
          (if (tl-abn-node-p param 'Declare)
              (progn
                (tl-aldor-scope--resolve-param-decl param)
                (tl-aldor-scope--walk-type (nth 2 param) globals local)
                (let ((entry (tl-aldor-scope--binding
                              param 'param tl-aldor-scope--self-domain)))
                  (when entry
                    (tl-aldor-scope--annotate (nth 1 param) entry)
                    (push entry local))))
            (tl-aldor-scope--walk-type param globals local)))
        (when result
          (tl-aldor-scope--walk-type result globals local)))))
   ((eq (car type) 'Apply)
    (if (and (tl-abn-node-p (nth 1 type) 'Id)
             (eq (tl-aldor-id-name-safe (nth 1 type)) 'Enumeration)
             (= (length type) 3)
             (tl-abn-node-p (nth 2 type) 'Id)
             (let ((name (tl-aldor-id-name-safe (nth 2 type))))
               (and name
                    (not (tl-aldor-scope--candidate-entries
                          name local globals)))))
        ;; The reference reader parses a bare argument to `Enumeration'
        ;; as an implicit type parameter declaration `(Declare x Type)',
        ;; so `Enumeration(x)' binds x rather than reporting it as an
        ;; unresolved type name.
        (let* ((head (nth 1 type))
               (arg (nth 2 type))
               (name (tl-aldor-id-name-safe arg))
               (type-entry (car (tl-aldor-scope--candidate-entries
                                 'Type local globals)))
               (ty (tl-abn-id 'Type))
               (entry (tl-aldor-scope--entry
                       name (tl-abn-id-srcpos arg) ty 'param
                       tl-aldor-scope--self-domain)))
          (when type-entry
            (tl-aldor-scope--annotate ty type-entry))
          (tl-aldor-scope--walk-type head globals local)
          (tl-aldor-scope--annotate arg entry)
          (tl-aldor-scope--note-type arg ty))
      (tl-aldor-scope--walk-type (nth 1 type) globals local)
      (mapc (lambda (child)
              (tl-aldor-scope--walk-type child globals local))
            (cddr type))))
   ((eq (car type) 'Comma)
    (mapc (lambda (child)
            (tl-aldor-scope--walk-type child globals local))
          (cdr type)))
   ((not (listp (cdr type))) type)
   (t
    (mapc (lambda (child)
            (tl-aldor-scope--walk-type child globals local))
          (cdr type))))
  type)

(defun tl-aldor-id-name-safe (node)
  "Return NODE's Id name without signalling for non-Ids."
  (and (tl-abn-node-p node 'Id) (tl-abn-id-name node)))

(defun tl-aldor-scope--bind-params (params env globals)
  "Annotate PARAMS, resolving types in ENV or GLOBALS, and extend ENV."
  (dolist (decl params)
    (tl-aldor-scope--resolve-param-decl decl)
    (let ((entry (tl-aldor-scope--binding decl 'param
                                         tl-aldor-scope--self-domain)))
      (when entry
        (tl-aldor-scope--walk-type (nth 2 decl) globals env)
        (tl-aldor-scope--annotate (nth 1 decl) entry)
        (push entry env))
      (dolist (enum (tl-aldor-scope--type-enum-entries (nth 2 decl)))
        (unless (assq (car enum) env)
          (push enum env)))))
  env)

;;; Domain members and body environment

(defun tl-aldor-scope--collect-body-definitions (node domain)
  "Return entries for definitions directly visible in body NODE of DOMAIN.
Only structural wrappers are descended into; a method body's own local
definitions stay local to that method."
  (let (out)
    (cl-labels
        ((walk (n)
           (cond
            ((not (consp n)) nil)
            ((memq (car n) '(Add With Extend Label))
             (walk (nth 2 n)))
            ((eq (car n) 'Default)
             (walk (nth 1 n)))
            ((eq (car n) 'Sequence)
             (dolist (child (cdr n)) (walk child)))
            ((eq (car n) 'Local)
             (walk (nth 1 n)))
            ((eq (car n) 'Assign)
             (let ((lhs (nth 1 n)))
               (cond
                ((tl-abn-node-p lhs 'Id)
                 (let ((name (tl-abn-id-name lhs)))
                   (when name
                     (push (tl-aldor-scope--entry
                            name (tl-abn-id-srcpos lhs) nil 'member domain)
                           out))))
                ((tl-abn-node-p lhs 'Declare)
                 (let ((name (tl-aldor-id-name-safe (nth 1 lhs))))
                   (when name
                     (push (tl-aldor-scope--entry
                            name (tl-abn-id-srcpos (nth 1 lhs))
                            (nth 2 lhs) 'member domain)
                           out))))
                ((tl-abn-node-p lhs 'Comma)
                 (dolist (target (cdr lhs))
                   (let* ((decl-p (tl-abn-node-p target 'Declare))
                          (id (if decl-p (nth 1 target) target))
                          (name (tl-aldor-id-name-safe id)))
                     (when name
                       (push (tl-aldor-scope--entry
                              name (tl-abn-id-srcpos id)
                              (and decl-p (nth 2 target))
                              'member domain)
                             out))))))))
            ((eq (car n) 'Exit)
             (walk (nth 2 n)))
            ((eq (car n) 'If)
             (walk (nth 2 n))
             (walk (nth 3 n)))
            ((eq (car n) 'Define)
             (let ((entry (tl-aldor-scope--define-binding
                           n 'member domain)))
               (when entry (push entry out))))
            ((eq (car n) 'Declare)
             (dolist (entry (tl-aldor-scope--declaration-entries
                             n 'value domain))
               (push entry out)))
            ((memq (car n) '(Import ForeignImport Builtin Export Inline))
             nil))))
      (walk node))
    (nreverse out)))

(defun tl-aldor-scope--sequence-imports (node)
  "Return the Import nodes visible anywhere in sequence NODE.
Imports are block-scoped in Aldor: an `import from D' in a block is
visible to statements both before and after the import declaration."
  (let (out)
    (cl-labels
        ((walk (n)
           (when (consp n)
             (cond
              ((memq (car n) '(Import ForeignImport Builtin))
               (push n out))
              ((eq (car n) 'Sequence)
               (dolist (child (cdr n)) (walk child)))
              ((memq (car n) '(Local Exit))
               (walk (nth 1 n)))))))
      (walk node))
    (nreverse out)))

(defun tl-aldor-scope--collect-body-imports (node)
  "Return the Import nodes directly visible in body NODE."
  (let (out)
    (cl-labels
        ((walk (n)
           (cond
            ((not (consp n)) nil)
            ((eq (car n) 'Import) (push n out))
            ((memq (car n) '(Add With Extend Label))
             (walk (nth 2 n)))
            ((eq (car n) 'Default)
             (walk (nth 1 n)))
            ((eq (car n) 'Local) (walk (nth 1 n)))
            ((eq (car n) 'Sequence)
             (dolist (child (cdr n)) (walk child)))
            ((eq (car n) 'If)
             (walk (nth 2 n))
             (walk (nth 3 n))))))
      (walk node))
    (nreverse out)))

(defun tl-aldor-scope--category-members (value &optional domain exporter-type)
  "Return member entries declared by category or domain VALUE.
The value is the `With'/`Add' body of a definition; its base
categories are followed through `tl-aldor-scope--domain-values'.
DOMAIN names the owner of declarations in VALUE and EXPORTER-TYPE is
the applied domain type whose instance they belong to."
  (let ((out nil)
        (seen (make-hash-table :test #'eq))
        (owner (or domain tl-aldor-scope--self-domain)))
    (cl-labels
        ((walk (node)
           (let ((node (tl-aldor-scope--type-core node)))
             (cond
              ((not (consp node)) nil)
              ((gethash node seen) nil)
              ((eq (car node) 'Id)
               (puthash node t seen)
               (let* ((name (tl-abn-id-name node))
                      (next (and tl-aldor-scope--domain-values
                                 (gethash name
                                          tl-aldor-scope--domain-values))))
                 (if next
                     (walk next)
                   (dolist (entry (tl-aldor-scope--asy-entries name))
                     (push entry out)))))
              ((eq (car node) 'Add)
               (puthash node t seen)
               (walk (nth 1 node))
               (when (memq (car-safe (nth 2 node)) '(With Add Extend))
                 (walk (nth 2 node))))
              ((eq (car node) 'With)
               (puthash node t seen)
               (dolist (decl (tl-aldor-scope--declares (nth 2 node)))
                 (dolist (entry (tl-aldor-scope--declaration-entries
                                 decl 'member owner owner exporter-type))
                   (push entry out)))
               (walk (nth 1 node)))
              ((eq (car node) 'Join)
               (puthash node t seen)
               (dolist (child (cdr node)) (walk child)))
              ((eq (car node) 'Apply)
               (puthash node t seen)
               (if (eq (tl-aldor-scope--id-name (nth 1 node)) 'Join)
                   (dolist (child (cddr node)) (walk child))
                 (let* ((head (tl-aldor-scope--domain-head-name node))
                        (next (and head tl-aldor-scope--domain-values
                                   (gethash head tl-aldor-scope--domain-values))))
                   (when next (walk next)))))
              ((memq (car node) '(Qualify RestrictTo PretendTo))
               (puthash node t seen)
               (let* ((head (tl-aldor-scope--domain-head-name node))
                      (next (and head tl-aldor-scope--domain-values
                                 (gethash head tl-aldor-scope--domain-values))))
                 (when next (walk next))))))))
      (walk value))
    (nreverse out)))

(defun tl-aldor-scope--type-members (type &optional domain exporter-type)
  "Return member entries named by the written domain TYPE.
DOMAIN and EXPORTER-TYPE describe the owning domain instance."
  (let* ((type (tl-aldor-scope--unwrap type))
         (owner (or domain tl-aldor-scope--self-domain))
         out)
    (when (tl-aldor-scope--arrow-p type)
      (setq type (tl-aldor-scope--unwrap (nth 3 type))))
    (cond
     ((tl-abn-node-p type 'With)
      (dolist (decl (tl-aldor-scope--declares (nth 2 type)))
        (dolist (entry (tl-aldor-scope--declaration-entries
                        decl 'member owner owner exporter-type))
          (push entry out)))
      (let ((head (tl-aldor-scope--domain-head-name (nth 1 type))))
        (when head
          (let ((value (and tl-aldor-scope--domain-values
                            (gethash head tl-aldor-scope--domain-values))))
            (when value
              (setq out (append (tl-aldor-scope--category-members
                                 value owner exporter-type)
                                out)))))))
     ((tl-abn-node-p type 'Apply)
      (let ((head (tl-aldor-scope--domain-head-name type)))
        (when head
          (let ((value (and tl-aldor-scope--domain-values
                            (gethash head tl-aldor-scope--domain-values))))
            (when value
              (setq out (append (tl-aldor-scope--category-members
                                 value owner exporter-type)
                                out))))))))
    out))

(defun tl-aldor-scope--domain-members (name env globals &optional exporter-type)
  "Return operations visible inside a body of domain NAME under ENV and GLOBALS.
EXPORTER-TYPE, when non-nil, is the applied domain instance whose
declared members are being looked up."
  (let (out)
    (when name
      (setq out (append (tl-aldor-scope--asy-entries name) out))
      (let ((value (and tl-aldor-scope--domain-values
                        (gethash name tl-aldor-scope--domain-values))))
        (when value
          (setq out (append (tl-aldor-scope--category-members
                             value name exporter-type)
                            out))))
      (dolist (entry (tl-aldor-scope--candidate-entries name env globals))
        (when (memq (tl-aldor-scope--entry-kind entry) '(def alias))
          (setq out (append (tl-aldor-scope--type-members
                             (tl-aldor-scope--entry-type entry)
                             name exporter-type)
                            out)))))
    out))

(defun tl-aldor-scope--domain-member-entries (domain env globals)
  "Return DOMAIN's member entries instantiated for DOMAIN's applied type.
DOMAIN is an applied domain type such as `D(Integer)' or a bare
domain name; its type parameters and self type `%' are substituted
against ENV and GLOBALS so the members have the monomorphic types of
that instance."
  (let* ((resolved (tl-aldor-scope--resolve-type-instance
                    domain env globals))
         (name (tl-aldor-scope--domain-head-name resolved))
         (params (and name (tl-aldor-scope--domain-params-for name)))
         (args (tl-aldor-scope--type-args resolved))
         (subst (append
                 (cl-loop for param in params
                          for arg in args
                          collect (cons param arg))
                 (and resolved
                      (list (cons '% resolved)
                            (cons name resolved)))))
         (members (and name
                       (tl-aldor-scope--domain-members
                        name env globals resolved))))
    (mapcar
     (lambda (entry)
       (let* ((member-name (tl-aldor-scope--entry-name entry))
              (type (tl-aldor-scope--subst-type
                     (tl-aldor-scope--entry-type entry) subst))
              (src (tl-aldor-scope--entry-src entry))
              (original (or (tl-aldor-scope--entry-original entry)
                            (and member-name
                                 (tl-aldor-scope--canonical-syme
                                  member-name src
                                  (tl-aldor-scope--entry-type entry)))))
              (exporter (or (tl-aldor-scope--entry-exporter entry) name)))
         (tl-aldor-scope--entry member-name src type 'member
                                name exporter resolved original)))
     members)))

(defun tl-aldor-scope--domain-member-access (head env globals)
  "Return (OP-ID . DOMAIN-TYPE) when HEAD denotes a qualified operation.
HEAD is either `(Qualify OP DOMAIN)' or a domain member selection
`(Apply DOMAIN OP)' whose OP names an exported member of DOMAIN;
ENV and GLOBALS resolve the domain and its members."
  (let (op domain)
    (cond
     ((and (tl-abn-node-p head 'Qualify)
           (tl-abn-node-p (nth 1 head) 'Id)
           (nth 2 head))
      (setq op (nth 1 head)
            domain (nth 2 head)))
     ((and (tl-abn-node-p head 'Apply)
           (= (length (cdr head)) 2)
           (tl-abn-node-p (nth 2 head) 'Id)
           (nth 1 head))
      (setq op (nth 2 head)
            domain (nth 1 head))))
    (when (and op domain)
      (let* ((name (tl-aldor-scope--id-name op))
             (resolved (tl-aldor-scope--resolve-type-instance
                        domain env globals))
             (members (and name
                           (tl-aldor-scope--domain-member-entries
                            resolved env globals))))
        (when (cl-some (lambda (entry)
                         (eq (tl-aldor-scope--entry-name entry) name))
                       members)
          (cons op resolved))))))

(defun tl-aldor-scope--member-arity (type)
  "Return the parameter count of arrow TYPE, or nil."
  (let ((chain (and type (tl-aldor-scope--arrow-chain type))))
    (and chain (length (car chain)))))

(defun tl-aldor-scope--interface-member-entry (entry members)
  "Return the interface member in MEMBERS matching implementation ENTRY.
The reference compiler gives an implementation declaration the same
monomorphic arrow type as the corresponding `with' declaration; the
written parameter names belong to the body and not to the syme type."
  (let* ((name (tl-aldor-scope--entry-name entry))
         (src (tl-aldor-scope--entry-src entry))
         (type (tl-aldor-scope--entry-type entry))
         (arity (tl-aldor-scope--member-arity type))
         (candidates
          (cl-remove-if-not
           (lambda (candidate)
             (and (eq (tl-aldor-scope--entry-name candidate) name)
                  (eq (tl-aldor-scope--entry-kind candidate) 'member)
                  (tl-aldor-scope--entry-type candidate)
                  (not (equal (tl-aldor-scope--entry-src candidate) src))))
           members)))
    (if arity
        (cl-find-if
         (lambda (candidate)
           (= arity
              (or (tl-aldor-scope--member-arity
                   (tl-aldor-scope--entry-type candidate))
                  -1)))
         candidates)
      (car candidates))))

(defun tl-aldor-scope--normalize-member-entry (entry members)
  "Return ENTRY with its type taken from the matching interface member.
MEMBERS lists the interface entries; when none matches, ENTRY is
returned unchanged."
  (let ((iface (and (eq (tl-aldor-scope--entry-kind entry) 'member)
                    (tl-aldor-scope--interface-member-entry entry members))))
    (if (null iface)
        entry
      (tl-aldor-scope--entry
       (tl-aldor-scope--entry-name entry)
       (tl-aldor-scope--entry-src entry)
       (tl-aldor-scope--entry-type iface)
       (tl-aldor-scope--entry-kind entry)
       (tl-aldor-scope--entry-domain entry)
       (tl-aldor-scope--entry-exporter entry)
       (tl-aldor-scope--entry-exporter-type entry)
       (tl-aldor-scope--entry-original entry)
       (tl-aldor-scope--entry-lib entry)))))

(defun tl-aldor-scope--body-env (body env globals name)
  "Return the environment for BODY under ENV and GLOBALS in domain NAME."
  (let* ((defs (tl-aldor-scope--collect-body-definitions body name))
         (imports (tl-aldor-scope--collect-body-imports body))
         (members (tl-aldor-scope--domain-members name env globals))
         ;; Implementation definitions keep their written body types;
         ;; the interface member list supplies category/prelude entries.
         (defs defs)
         (local (append defs members env))
         (extras nil))
    (dolist (entry (append members defs))
      (let ((type (tl-aldor-scope--entry-type entry)))
        (when type
          (dolist (enum (tl-aldor-scope--type-enum-entries type))
            (unless (or (assq (car enum) local)
                        (assq (car enum) extras))
              (push enum extras))))))
    (setq local (append local (nreverse extras)))
    (dolist (import imports)
      (setq local (tl-aldor-scope--extend import local globals)))
    local))

;;; Extending the environment

(defun tl-aldor-scope--env-value-entry (name env)
  "Return the visible local value/parameter entry named NAME in ENV."
  (and name
       (cl-find-if
        (lambda (entry)
          (and (eq (tl-aldor-scope--entry-name entry) name)
               (memq (tl-aldor-scope--entry-kind entry) '(value param))))
        env)))

(defun tl-aldor-scope--assign-entry (target type env)
  "Return (ENTRY . EXISTING-P) for assignment TARGET of TYPE under ENV.
An assignment to an already-bound local variable reuses its declaration
entry, so all uses keep pointing at the original declaration position.
A new name receives a value entry at the assignment target's position."
  (let* ((name (and (tl-abn-node-p target 'Id)
                    (tl-abn-id-name target)))
         (existing (and name (tl-aldor-scope--env-value-entry name env))))
    (if existing
        (cons existing t)
      (cons (and name
                 (tl-aldor-scope--entry
                  name (tl-abn-id-srcpos target) type 'value
                  tl-aldor-scope--self-domain))
            nil))))

(defun tl-aldor-scope--collect-expr-assigns (node env globals)
  "Return ENV extended with assignments to names inside expression NODE.
Assignments evaluated as part of a condition or argument remain visible
to the statements that follow, as in `zero?(sgn := sign x) => 0; sgn < 0'."
  (cond
   ((not (consp node)) env)
   ((eq (car node) 'Assign)
    (let ((local (tl-aldor-scope--collect-expr-assigns
                  (nth 2 node) env globals)))
      (tl-aldor-scope--extend node local globals)))
   ((memq (car node) '(Apply Test Not Exit Or And Comma Sequence))
    (let ((local env))
      (dolist (child (cdr node))
        (setq local (tl-aldor-scope--collect-expr-assigns
                     child local globals)))
      local))
   ((eq (car node) 'If)
    ;; Only the condition executes unconditionally before either branch.
    (tl-aldor-scope--collect-expr-assigns (nth 1 node) env globals))
   ((eq (car node) 'While)
    (tl-aldor-scope--collect-expr-assigns (nth 1 node) env globals))
   ((eq (car node) 'Repeat)
    (let ((local env))
      (dolist (iter (nthcdr 2 node))
        (if (tl-abn-node-p iter 'For)
            (setq local (tl-aldor-scope--collect-env iter local globals))
          (setq local (tl-aldor-scope--collect-expr-assigns
                       (if (tl-abn-node-p iter 'While) (nth 1 iter) iter)
                       local globals))))
      (tl-aldor-scope--collect-expr-assigns (nth 1 node) local globals)))
   ((eq (car node) 'Free)
    (if (tl-abn-node-p (nth 1 node) 'Assign)
        (tl-aldor-scope--collect-expr-assigns (nth 1 node) env globals)
      (let ((local env))
        (dolist (id (if (tl-abn-node-p (nth 1 node) 'Comma)
                        (cdr (nth 1 node))
                      (list (nth 1 node))))
          (when (tl-abn-node-p id 'Id)
            (let ((name (tl-abn-id-name id)))
              (when name
                (setq local
                      (cons (tl-aldor-scope--entry
                             name (tl-abn-id-srcpos id) nil 'value
                             tl-aldor-scope--self-domain)
                            local))))))
        local)))
   ((eq (car node) 'Qualify)
    (tl-aldor-scope--collect-expr-assigns (nth 1 node) env globals))
   (t env)))

(defun tl-aldor-scope--extend (node env globals)
  "Extend ENV with the binding NODE introduces, resolving types in GLOBALS."
  (cond
   ((not (consp node)) env)
   ((eq (car node) 'Define)
    (let ((entry (tl-aldor-scope--define-binding
                  node 'def tl-aldor-scope--self-domain)))
      (if entry (cons entry env) env)))
   ((eq (car node) 'Declare)
    ;; A `local c: Character;' declaration binds C for the rest of
    ;; the enclosing sequence, exactly like a `:=` definition.
    (let ((entries (tl-aldor-scope--declaration-entries
                    node 'value tl-aldor-scope--self-domain)))
      (append entries env)))
   ((eq (car node) 'Local)
    (let ((inner (nth 1 node)))
      (cond
       ((memq (car-safe inner) '(Define Declare Sequence Local))
        (tl-aldor-scope--extend inner env globals))
       ((and (tl-abn-node-p inner 'Assign)
             (tl-abn-node-p (nth 1 inner) 'Declare))
        (let ((entries (tl-aldor-scope--declaration-entries
                        (nth 1 inner) 'value tl-aldor-scope--self-domain)))
          (append entries env)))
       ((tl-abn-node-p inner 'Assign)
        (tl-aldor-scope--collect-expr-assigns inner env globals))
       (t env))))
   ((memq (car node) '(Exit If While))
    (tl-aldor-scope--collect-expr-assigns
     (nth 1 node) env globals))
   ((eq (car node) 'Repeat)
    ;; A while condition can introduce a variable used by the body and
    ;; also assigned by loop iterations; generator variables stay local.
    (let ((local env))
      (dolist (iter (nthcdr 2 node))
        (cond
         ((tl-abn-node-p iter 'While)
          (setq local (tl-aldor-scope--collect-expr-assigns
                       (nth 1 iter) local globals)))
         ((tl-abn-node-p iter 'For)
          (setq local (tl-aldor-scope--collect-env iter local globals)))))
      (tl-aldor-scope--collect-expr-assigns (nth 1 node) local globals)))
   ((eq (car node) 'Free)
    (if (tl-abn-node-p (nth 1 node) 'Assign)
        (tl-aldor-scope--collect-expr-assigns (nth 1 node) env globals)
      (let ((local env))
        (dolist (id (if (tl-abn-node-p (nth 1 node) 'Comma)
                        (cdr (nth 1 node))
                      (list (nth 1 node))))
          (when (tl-abn-node-p id 'Id)
            (let ((name (tl-abn-id-name id)))
              (when name
                (setq local
                      (cons (tl-aldor-scope--entry
                             name (tl-abn-id-srcpos id) nil 'value
                             tl-aldor-scope--self-domain)
                            local))))))
        local)))
   ((eq (car node) 'Sequence)
    ;; A body's imports are often grouped in a nested sequence.  They
    ;; are visible to the definitions that follow in the enclosing
    ;; sequence, so extending a sequence must fold in its members.
    (dolist (child (cdr node))
      (setq env (tl-aldor-scope--extend child env globals)))
    env)
   ((memq (car node) '(Import ForeignImport Builtin))
    ;; An import list is written in the importing file, so its names
    ;; and types need no archive: bind them for the following forms.
    (dolist (decl (tl-aldor-scope--import-declares node))
      (dolist (entry (tl-aldor-scope--declaration-entries
                      decl 'import tl-aldor-scope--self-domain))
        (tl-aldor-scope--note-external (car entry))
        (setq env (cons entry env))))
    ;; `import from D' writes no list: D's exports come from its
    ;; installed `.asy' summary.  An explicit list does not import the
    ;; rest of D, so only the bare form consults the archive.
    (when (and (eq (car node) 'Import)
               (let ((list (nth 1 node)))
                 (or (null list)
                     (tl-abn-node-p list 'Nothing))))
      (dolist (target (tl-aldor-scope--import-targets node env globals))
        (let* ((head (tl-aldor-scope--type-head-name target))
               (branches (and (memq head '(Union Record))
                              (tl-abn-node-p target 'Apply)
                              (cl-remove-if-not
                               (lambda (x) (tl-abn-node-p x 'Declare))
                               (cddr target)))))
          (if branches
              ;; Importing from a Union (or Record) exposes the
              ;; operations of each branch/field domain.  `Cons' in
              ;; `sal_sexpr.as' is reached through `import from Rep'
              ;; where `Rep == Union(... CONS: Cons)'.
              (dolist (decl branches)
                (let* ((btype (tl-aldor-scope--resolve-alias
                               (nth 2 decl) env globals))
                       (bhead (tl-aldor-scope--type-head-name btype)))
                  (when bhead
                    (let ((tl-aldor-scope--self-domain bhead))
                      (dolist (entry (tl-aldor-scope--domain-members
                                      bhead env globals))
                        (let* ((type (tl-aldor-scope--subst-type
                                      (tl-aldor-scope--entry-type entry)
                                      (list (cons '% (tl-abn-id bhead)))))
                               (imported (tl-aldor-scope--entry
                                          (tl-aldor-scope--entry-name entry)
                                          (tl-aldor-scope--entry-src entry)
                                          type 'import bhead bhead)))
                          (setq env (cons imported env))))))))
            (let ((imported (tl-aldor-scope--instantiate-asy-entries
                             head target env globals)))
              (dolist (entry imported)
                ;; A body-local import shadows an outer one, so the entry is
                ;; consed even when the same name is already visible.
                (tl-aldor-scope--note-external (car entry))
                (setq env (cons entry env)))
              ;; Importing a domain also makes the enumerators named in
              ;; its exported signatures visible, e.g. `import from
              ;; BooleanFold' brings the `and'/`or' tags of `/' and
              ;; `import from Token' the tag constants of its fields.
              (dolist (entry imported)
                (dolist (enum (tl-aldor-scope--type-enum-entries
                               (tl-aldor-scope--entry-type entry)))
                  (unless (assq (car enum) env)
                    (setq env (cons enum env))))))))))
    env)
   ((and (tl-abn-node-p node 'Assign)
         (tl-abn-node-p (nth 1 node) 'Declare))
    (let* ((entries (tl-aldor-scope--declaration-entries
                     (nth 1 node) 'value tl-aldor-scope--self-domain))
           (local (tl-aldor-scope--collect-expr-assigns
                   (nth 2 node) env globals)))
      (append entries local)))
   ((and (tl-abn-node-p node 'Assign)
         (tl-abn-node-p (nth 1 node) 'Id))
    (let* ((id (nth 1 node))
           (name (tl-abn-id-name id))
           (local (tl-aldor-scope--collect-expr-assigns
                   (nth 2 node) env globals))
           (type (or (let ((e (tl-aldor-scope--env-value-entry name local)))
                       (and e (tl-aldor-scope--entry-type e)))
                     (tl-aldor-scope--infer-type (nth 2 node) local globals)
                     (tl-aldor-scope--infer-type node local globals))))
      (if name
          (let ((cell (tl-aldor-scope--assign-entry id type local)))
            (if (and (car cell) (not (cdr cell)))
                (cons (car cell) local)
              local))
        local)))
   ((and (tl-abn-node-p node 'Assign)
         (tl-abn-node-p (nth 1 node) 'Comma))
    ;; `(a, b) := e' binds every target for the rest of the sequence.
    ;; The right-hand side's static tuple type gives each target its
    ;; component type, so later calls can resolve overloads on it.
    (let* ((rhs-type (tl-aldor-scope--infer-type (nth 2 node) env globals))
           (components (tl-aldor-scope--tuple-component-types rhs-type)))
      (dolist (target (cdr (nth 1 node)))
        (let* ((decl-p (tl-abn-node-p target 'Declare))
               (id (if decl-p (nth 1 target) target))
               (name (and (tl-abn-node-p id 'Id)
                          (tl-abn-id-name id)))
               (ctype (if decl-p (nth 2 target) (pop components))))
          (when name
            (if decl-p
                (setq env (cons (tl-aldor-scope--entry
                                 name (tl-abn-id-srcpos id) ctype
                                 'value tl-aldor-scope--self-domain)
                                env))
              (let ((cell (tl-aldor-scope--assign-entry id ctype env)))
                (when (and (car cell) (not (cdr cell)))
                  (setq env (cons (car cell) env)))))))))
    env)
   (t env)))

;;; Inference

(defun tl-aldor-scope--tuple-component-types (type)
  "Return the component types of tuple TYPE, or nil.
A parenthesized multiple result such as `divide' returns is a `Comma'
node; `Tuple' applications are handled as well."
  (let ((type (tl-aldor-scope--unwrap type)))
    (cond
     ((tl-abn-node-p type 'Comma)
      (mapcar #'tl-aldor-scope--unwrap (cdr type)))
     ((and (tl-abn-node-p type 'Apply)
           (memq (tl-aldor-scope--type-head-name type) '(Tuple Cross)))
      (mapcar #'tl-aldor-scope--unwrap (cddr type)))
     (t nil))))

(defun tl-aldor-scope--numeric-id-p (name)
  "Return non-nil when NAME is a decimal literal identifier."
  (and name (string-match-p "\\`[0-9]+\\'" (symbol-name name))))

(defun tl-aldor-scope--infer-type (node env globals &optional expected)
  "Return the static type of expression NODE under ENV and GLOBALS.
EXPECTED is the coerced target type, if any.  Only the shapes the
lowering can use are inferred: identifiers, lambdas, applications
whose head has an arrow type, projections of a written Record/Union
type, and the wrappers that pass a type through.  Anything else stays
untyped instead of being guessed."
  (or (tl-aldor-scope--node-type node)
      (cond
       ((not (consp node)) nil)
       ((eq (car node) 'Id)
        (let ((name (tl-abn-id-name node)))
          (cond
           ((tl-aldor-scope--numeric-id-p name)
            (or (and expected
                     (tl-aldor-scope--name-type name env globals expected))
                (tl-aldor-scope--name-type name env globals)
                (and tl-aldor-scope--self-domain
                     (tl-abn-id tl-aldor-scope--self-domain))
                (tl-abn-id 'MachineInteger)))
           ((eq name '%)
            (and tl-aldor-scope--self-domain
                 (tl-abn-id tl-aldor-scope--self-domain)))
           (t
            (tl-aldor-scope--name-type name env globals expected)))))
       ((eq (car node) 'Declare) (nth 2 node))
       ((memq (car node) '(Define Declare))
        (let ((decl (nth 1 node)))
          (and (tl-abn-node-p decl 'Declare) (nth 2 decl))))
       ((eq (car node) 'Lambda)
        (let* ((params (nth 1 node))
               (decls (cond ((tl-abn-node-p params 'Comma) (cdr params))
                            ((tl-abn-node-p params 'Declare) (list params))
                            (t nil)))
               (body-env (tl-aldor-scope--bind-params decls env globals))
               (rtype (nth 2 node))
               (rtype (if (tl-abn-node-p rtype 'Nothing) nil rtype))
               (body-type (tl-aldor-scope--infer-type
                           (nth 3 node) body-env globals rtype)))
          (tl-aldor-scope--lambda-type
           node (or body-type
                    (and expected
                         (tl-aldor-scope--type-head-name expected)
                         (nth 3 expected))))))
       ((eq (car node) 'Where)
        (let ((inner (tl-aldor-scope--extend (nth 1 node) env globals)))
          (tl-aldor-scope--infer-type (nth 2 node) inner globals expected)))
       ((eq (car node) 'Sequence)
        (let ((last nil) (local env))
          (dolist (child (cdr node))
            (unless (tl-abn-node-p child 'Nothing)
              (setq last child))
            (setq local (tl-aldor-scope--extend child local globals)))
          (tl-aldor-scope--infer-type last local globals expected)))
       ((eq (car node) 'Label)
        (tl-aldor-scope--infer-type (nth 2 node) env globals expected))
       ((memq (car node) '(Test Exit Return))
        (tl-aldor-scope--infer-type (nth 1 node) env globals expected))
       ((eq (car node) 'Qualify)
        (let ((access (tl-aldor-scope--domain-member-access
                       node env globals)))
          (if access
              (let* ((op-name (tl-aldor-scope--id-name (car access)))
                     (entry
                      (cl-find op-name
                               (tl-aldor-scope--domain-member-entries
                                (cdr access) env globals)
                               :key (lambda (e)
                                      (tl-aldor-scope--entry-name e)))))
                (and entry (tl-aldor-scope--entry-type entry)))
            (tl-aldor-scope--resolve-alias (nth 2 node) env globals))))
       ((memq (car node) '(PretendTo RestrictTo CoerceTo))
        ;; The second operand is the target type; the value's static
        ;; type is that type, not the source's.
        (tl-aldor-scope--resolve-alias (nth 2 node) env globals))
       ((eq (car node) 'Assign)
        (let ((lhs (nth 1 node)))
          (or (and (tl-abn-node-p lhs 'Declare) (nth 2 lhs))
              (and (tl-abn-node-p lhs 'Id)
                   (tl-aldor-scope--name-type
                    (tl-abn-id-name lhs) env globals))
              (tl-aldor-scope--infer-type (nth 2 node) env globals expected))))
       ((eq (car node) 'If)
        (or (tl-aldor-scope--infer-type (nth 2 node) env globals expected)
            (tl-aldor-scope--infer-type (nth 3 node) env globals expected)))
       ((eq (car node) 'Comma)
        ;; A parenthesised value list `(a, b)' constructs a `Cross'
        ;; aggregate.  Its component types let overloads distinguish
        ;; `Cross((T,R) -> R, R)' from `Cross((R,T) -> R, R)'.
        (let ((types (mapcar (lambda (child)
                               (tl-aldor-scope--infer-type
                                child env globals))
                             (cdr node))))
          (and types
               (cl-every #'identity types)
               (apply #'tl-abn-node 'Apply (tl-abn-id 'Cross) types))))
       ((eq (car node) 'Apply)
        (tl-aldor-scope--infer-apply node env globals expected))
       ((eq (car node) 'Collect)
        (let* ((for (nth 2 node))
               (local (if (tl-abn-node-p for 'For)
                          (tl-aldor-scope--collect-env for env globals)
                        env))
               (elt (and (or (tl-abn-node-p for 'For)
                             (null for))
                         (tl-aldor-scope--infer-type
                          (nth 1 node) local globals expected))))
          (and elt
               (tl-abn-node 'Apply (tl-abn-id 'Generator) elt))))
       ((eq (car node) 'With)
        (tl-aldor-scope--infer-type (nth 2 node) env globals expected))
       ((eq (car node) 'Add)
        (tl-aldor-scope--infer-type (nth 2 node) env globals expected))
       (t nil))))

(defun tl-aldor-scope--infer-apply (node env globals &optional expected)
  "Return the type of Apply NODE under ENV and GLOBALS, or nil.
EXPECTED is the coerced target type, if any."
  (let* ((head (nth 1 node))
         (args (cddr node))
         (access (tl-aldor-scope--domain-member-access head env globals))
         (name (cond
                (access (tl-aldor-scope--id-name (car access)))
                (t (tl-aldor-scope--id-name head))))
         (arg-types (mapcar (lambda (arg)
                              (tl-aldor-scope--infer-type arg env globals))
                            args))
         (entries
          (cond
           (access
            (let ((op-name (tl-aldor-scope--id-name (car access))))
              (cl-remove-if-not
               (lambda (entry)
                 (eq (tl-aldor-scope--entry-name entry) op-name))
               (tl-aldor-scope--domain-member-entries
                (cdr access) env globals))))
           (name
            (tl-aldor-scope--candidate-entries name env globals))))
         (selected (and entries
                        (tl-aldor-scope--select-candidate
                         entries arg-types expected))))
    (cond
     (selected
      (let* ((entry (car selected))
             (subst (cdr selected))
             (type (tl-aldor-scope--selected-type entry subst))
             (chain (tl-aldor-scope--arrow-chain type))
             (params (car chain))
             (result (cdr chain))
             (n (length args)))
        (cond
         ((= n (length params)) result)
         ((< n (length params))
          (tl-aldor-scope--make-arrow (nthcdr n params) result))
         (t nil))))
     ((and (tl-abn-node-p head 'Id)
           (eq (tl-abn-id-name head) 'bracket))
      (cond
       ((and expected
             (memq (tl-aldor-scope--type-head-name expected)
                   '(Record Union Array Vector PrimitiveArray
                     PackedPrimitiveArray String)))
        expected)
       ((and (= (length args) 1)
             (tl-abn-node-p (car args) 'Collect))
        (tl-aldor-scope--infer-type (car args) env globals expected))
       (t
        (let* ((elt (or (and args
                             (tl-aldor-scope--infer-type
                              (car args) env globals))
                        (and expected
                             (tl-aldor-scope--type-head-name expected)
                             (nth 2 expected)))))
          (and elt
               (tl-abn-node 'Apply (tl-abn-id 'List) elt))))))
     (t
      (let* ((ty (tl-aldor-scope--resolve-alias
                  (tl-aldor-scope--unwrap
                   (tl-aldor-scope--infer-type head env globals expected))
                  env globals))
             (head-name (tl-aldor-scope--type-head-name ty)))
        (cond
         ((and ty (tl-aldor-scope--arrow-p ty))
          (let* ((chain (tl-aldor-scope--arrow-chain ty))
                 (params (car chain))
                 (result (cdr chain))
                 (n (length args)))
            (cond ((= n (length params)) result)
                  ((< n (length params))
                   (tl-aldor-scope--make-arrow
                    (nthcdr n params) result))
                  (t nil))))
         ((and (memq head-name '(Record Union))
               (= (length node) 3)
               (tl-abn-node-p (nth 2 node) 'Id))
          (tl-aldor-scope--field-type
           nil ty (tl-abn-id-name (nth 2 node))))
         ((and head-name
               (memq head-name
                     '(PrimitiveArray PackedPrimitiveArray ArrayType Array Vector String))
               (= (length args) 1))
          (nth 2 ty))
         (t nil)))))))

;;; Walking

(defun tl-aldor-scope--bracket-synthetic-selection
    (node expected env globals)
  "Return a synthetic bracket selection for NODE with aggregate EXPECTED.
EXPECTED is resolved under ENV and GLOBALS.  The reference compiler
gives a bracket literal coerced to a Record or Union the aggregate type
as its exporter and a specialized arrow type whose parameters are the
aggregate's fields or selected branch.  Its `original' syme carries the
same parameters with the self type as result.  Selecting a random
archive `bracket' overload would attach the wrong exporter and break
type-directed lowering."
  (let* ((args (cddr node))
         (ty (and expected
                  (tl-aldor-scope--resolve-alias expected env globals)))
         (head (and ty (tl-aldor-scope--type-head-name ty)))
         (declares (and (memq head '(Record Union))
                        (tl-abn-node-p ty 'Apply)
                        (cl-remove-if-not
                         (lambda (x) (tl-abn-node-p x 'Declare))
                         (cddr ty)))))
    (when declares
      (let* ((params
              (if (eq head 'Union)
                  (let ((arg (car args)))
                    (or (and (tl-abn-node-p arg 'Id)
                             (cl-find (tl-abn-id-name arg) declares
                                      :key (lambda (d)
                                             (tl-aldor-scope--id-name
                                              (nth 1 d)))))
                        (let ((arg-type
                               (tl-aldor-scope--infer-type
                                arg env globals)))
                          (and arg-type
                               (cl-find (tl-aldor-scope--type-head-name
                                         arg-type)
                                        declares
                                        :key (lambda (d)
                                               (tl-aldor-scope--type-head-name
                                                (nth 2 d))))))
                        (car declares)))
                declares))
             (param-node (cons 'Comma params))
             (arrow (tl-abn-id '->))
             (use-type (tl-abn-node 'Apply arrow param-node ty))
             (orig-type (tl-abn-node
                         'Apply (tl-abn-id '->)
                         (cons 'Comma params)
                         (tl-abn-id '%)))
             (original (tl-aldor-scope--canonical-syme
                        'bracket nil orig-type))
             (entry (tl-aldor-scope--entry
                     'bracket nil use-type 'import head head ty
                     original)))
        ;; A bracketed Record whose local domain defines a bracket
        ;; member for this call's arity keeps that member; only the
        ;; generic language bracket is replaced.  A local member for a
        ;; different arity (List's unary Tuple/Generator constructors)
        ;; does not capture a multi-field Record literal.
        (and (not (cl-some
                   (lambda (candidate)
                     (and (eq (tl-aldor-scope--entry-kind candidate) 'member)
                          (let ((chain
                                 (tl-aldor-scope--arrow-chain
                                  (tl-aldor-scope--entry-type candidate))))
                            (and chain
                                 (= (length (car chain)) (length args))))))
                   (tl-aldor-scope--candidate-entries
                    'bracket env globals)))
             (cons entry nil))))))

(defun tl-aldor-scope--apply-selection (node env globals expected)
  "Return the selected candidate for Apply NODE under ENV, GLOBALS and EXPECTED.
The result is (ENTRY . SUBST), or nil when the head is not an
overloadable name.  A bracket expression is typed by its expected
aggregate or by `--infer-apply', not by the many archive `bracket'
exports."
  (let* ((head (nth 1 node))
         (args (cddr node))
         (access (tl-aldor-scope--domain-member-access head env globals))
         (name (cond
                (access (tl-aldor-scope--id-name (car access)))
                (t (tl-aldor-scope--id-name head))))
         (arg-types (mapcar (lambda (arg)
                              ;; A numeric literal adapts to the
                              ;; candidate's parameter, so it does not
                              ;; vote by its default type during
                              ;; overload selection.
                              (unless (and (tl-abn-node-p arg 'Id)
                                           (tl-aldor-scope--numeric-id-p
                                            (tl-abn-id-name arg)))
                                (tl-aldor-scope--infer-type arg env globals)))
                            args))
         (entries
          (cond
           (access
            (let ((op-name (tl-aldor-scope--id-name (car access))))
              (cl-remove-if-not
               (lambda (entry)
                 (eq (tl-aldor-scope--entry-name entry) op-name))
               (tl-aldor-scope--domain-member-entries
                (cdr access) env globals))))
           (name
            (tl-aldor-scope--candidate-entries name env globals)))))
    (or (and (eq name 'bracket)
             (tl-aldor-scope--bracket-synthetic-selection
              node expected env globals))
        (and entries
             (not (and (eq name 'bracket)
                       (tl-aldor-scope--bracket-arg-expectations
                        expected args env globals)
                       ;; A bracket coerced to a Union constructs the union
                       ;; value itself, not a method of the enclosing domain.
                       ;; A Record coercion may still name a domain's own
                       ;; local bracket constructors (as in `sal_langx'),
                       ;; whose parameter types pick the overload.
                       (or (eq (tl-aldor-scope--type-head-name
                                (tl-aldor-scope--resolve-alias
                                 expected env globals))
                               'Union)
                           (not (cl-some (lambda (entry)
                                           (eq (tl-aldor-scope--entry-kind entry)
                                               'member))
                                         entries)))))
             (tl-aldor-scope--select-candidate
              entries arg-types expected)))))

(defun tl-aldor-scope--bracket-arg-expectations (expected args env globals)
  "Return the expected type of each element in ARGS under EXPECTED.
ENV and GLOBALS resolve aliases.  A bracket coerced to a Record gets
each field's declared type; an array-like bracket gets its element
type.  Anything else yields nil so the arguments are walked without an
expectation."
  (when expected
    (let* ((ty (tl-aldor-scope--resolve-alias expected env globals))
           (head (and (tl-abn-node-p ty 'Apply)
                      (tl-aldor-scope--type-head-name ty))))
      (cond
       ((and (eq head 'Record) (= (length args) (length (cddr ty))))
        (mapcar (lambda (decl)
                  (and (tl-abn-node-p decl 'Declare) (nth 2 decl)))
                (cddr ty)))
       ((memq head '(Array Vector PrimitiveArray PackedPrimitiveArray ArrayType))
        (make-list (length args) (nth 2 ty)))
       ((eq head 'Union)
        ;; A union bracket wraps one branch; each candidate value is
        ;; scored against the union's branch types.
        (make-list (length args) expected))
       (t nil)))))

(defun tl-aldor-scope--walk (node env globals &optional expected)
  "Annotate NODE with the lexical ENV and file-scope GLOBALS.
EXPECTED, when present, is the type the surrounding expression wants;
it selects between overloads and types literal aggregates."
  (cond
   ((not (consp node)) nil)
   ((eq (car node) 'Id)
    (let* ((name-cell (tl-abn-id-name-cell node))
           (name (tl-abn-id-name node))
           (nil-p (and name-cell (null (cdr name-cell))))
           (numeric (tl-aldor-scope--numeric-id-p name))
           (self (and (eq name '%)
                      tl-aldor-scope--self-domain))
           (entries (and name (not self)
                         (or (not numeric) expected)
                         (tl-aldor-scope--candidate-entries
                          name env globals)))
           (entry (and entries
                       (tl-aldor-scope--value-entry entries expected))))
      (cond
       (self
        (tl-aldor-scope--annotate
         node (tl-aldor-scope--entry
               '% nil "-- Domain --" 'self))
        (tl-aldor-scope--note-type node (tl-abn-id self)))
       (entry
        (tl-aldor-scope--annotate node entry)
        (let ((entry-type (tl-aldor-scope--entry-type entry)))
          (when entry-type
            (tl-aldor-scope--note-type node entry-type))))
       (numeric
        (let* ((num-type (if (and expected
                                  (not (tl-aldor-scope--type-head-name
                                        expected)))
                             expected
                           (if tl-aldor-scope--self-domain
                               (tl-abn-id tl-aldor-scope--self-domain)
                             (tl-abn-id 'MachineInteger)))))
          (tl-aldor-scope--annotate
           node (tl-aldor-scope--entry
                 name (tl-abn-id-srcpos node) num-type
                 'value tl-aldor-scope--self-domain))
          (tl-aldor-scope--note-type node num-type)))
       (nil-p
        (let* ((nil-type (or (and expected
                                  (not (tl-aldor-scope--contains-node-p
                                        expected node))
                                  expected)
                             (and tl-aldor-scope--self-domain
                                  (tl-abn-id tl-aldor-scope--self-domain))
                             (tl-abn-id 'Pointer))))
          (tl-aldor-scope--annotate
           node (tl-aldor-scope--entry
                 nil (tl-abn-id-srcpos node) nil-type
                 'value tl-aldor-scope--self-domain))
          (tl-aldor-scope--note-type node nil-type)))
       ((eq name 'case)
        ;; `case' is a language operator testing a Union tag; when no
        ;; user definition shadows it, bind it as a built-in selector.
        (let ((entry (tl-aldor-scope--entry
                      name (tl-abn-id-srcpos node) nil 'builtin)))
          (tl-aldor-scope--annotate node entry)
          (tl-aldor-scope--note-type node nil)))
       (name
        (tl-aldor-scope--record-unresolved
         name (tl-abn-id-srcpos node))))))
   ((eq (car node) 'Declare)
    (tl-aldor-scope--walk-type (nth 2 node) globals env)
    (let ((entries (tl-aldor-scope--declaration-entries node)))
      (dolist (target (tl-aldor-scope--declaration-targets node))
        (let* ((name (tl-aldor-id-name-safe target))
               (src (tl-abn-id-srcpos target))
               (selected
                (or (cl-find-if
                     (lambda (candidate)
                       (and (equal (tl-aldor-scope--entry-src candidate) src)
                            (eq (tl-aldor-scope--entry-name candidate) name)))
                     entries)
                    (and name
                         (cl-find-if
                          (lambda (candidate)
                            (and (equal (tl-aldor-scope--entry-src candidate)
                                        src)
                                 (eq (tl-aldor-scope--entry-name candidate)
                                     name)))
                          (tl-aldor-scope--candidate-entries
                           name env globals))))))
          (tl-aldor-scope--annotate
           target
           (or selected
               (and (tl-abn-id-name-cell target)
                    (tl-aldor-scope--entry
                     name src (nth 2 node) 'value
                     tl-aldor-scope--self-domain))))))))
   ((eq (car node) 'Define)
    (let ((decl (nth 1 node)))
      (if (tl-abn-node-p decl 'Id)
          ;; A type alias: its value is a type expression, not code.
          (let* ((name (tl-abn-id-name decl))
                 (src (tl-abn-id-srcpos decl))
                 (entry (or (and name
                                 (cl-find-if
                                  (lambda (candidate)
                                    (and (eq (tl-aldor-scope--entry-kind
                                              candidate)
                                             'alias)
                                         (equal
                                          (tl-aldor-scope--entry-src
                                           candidate)
                                          src)))
                                  (tl-aldor-scope--candidate-entries
                                   name env globals)))
                            (tl-aldor-scope--define-binding node 'alias))))
            (when entry
              (tl-aldor-scope--annotate decl entry))
            (tl-aldor-scope--walk-type (nth 2 node) globals env))
        (let* ((existing
                (and (tl-abn-node-p decl 'Declare)
                     (let ((name (tl-aldor-id-name-safe (nth 1 decl)))
                           (src (tl-abn-id-srcpos (nth 1 decl))))
                       (cl-find-if
                        (lambda (candidate)
                          (and (eq (tl-aldor-scope--entry-name candidate)
                                   name)
                               (equal (tl-aldor-scope--entry-src candidate)
                                      src)))
                        env))))
               (entry (or existing
                          (tl-aldor-scope--binding
                           decl 'def tl-aldor-scope--self-domain)))
               (type (and (tl-abn-node-p decl 'Declare) (nth 2 decl)))
               (body (nth 2 node))
               (core (tl-aldor-scope--type-core body))
               (name (and entry (car entry)))
               (domain-body-p (and name
                                   (memq (car-safe core)
                                         '(Add With Extend))))
               (self (if domain-body-p
                         name
                       tl-aldor-scope--self-domain))
               (defaults (if domain-body-p
                             (tl-aldor-scope--collect-param-defaults
                              core)
                           tl-aldor-scope--parameter-defaults)))
          (let ((tl-aldor-scope--self-domain self)
                (tl-aldor-scope--parameter-defaults defaults))
            (when entry
              (tl-aldor-scope--annotate (nth 1 decl) entry))
            (let ((body-env (if entry (cons entry env) env)))
              (when type
                (tl-aldor-scope--walk-type type globals env)
                (setq body-env
                      (tl-aldor-scope--bind-params
                       (tl-aldor-scope--arrow-param-decls type)
                       body-env globals)))
              (when domain-body-p
                (setq body-env (tl-aldor-scope--body-env
                                core body-env globals name)))
              (tl-aldor-scope--walk
               body body-env globals
               (and type
                    (let ((chain (tl-aldor-scope--arrow-chain type)))
                      (if chain (cdr chain) type))))
              (when (and type (not domain-body-p))
                ;; The declared type also types the value expression; a
                ;; bracket literal (`[7, true]') is lowered through it.
                (tl-aldor-scope--note-type body type))
              (tl-aldor-scope--note-type node type)))))))
   ((eq (car node) 'Lambda)
    (let* ((params (nth 1 node))
           (decls (cond ((tl-abn-node-p params 'Comma) (cdr params))
                        ((tl-abn-node-p params 'Declare) (list params))
                        (t nil)))
           (rtype (nth 2 node))
           (rtype (if (tl-abn-node-p rtype 'Nothing) nil rtype))
           (body-env (tl-aldor-scope--bind-params decls env globals)))
      (tl-aldor-scope--walk-type (nth 2 node) globals env)
      (tl-aldor-scope--walk (nth 3 node) body-env globals rtype)
      (tl-aldor-scope--note-type
       node (tl-aldor-scope--lambda-type
             node (or (and rtype
                           (tl-aldor-scope--infer-type
                            (nth 3 node) body-env globals rtype))
                      (tl-aldor-scope--infer-type
                       (nth 3 node) body-env globals))))))
   ((eq (car node) 'Qualify)
    (let ((access (tl-aldor-scope--domain-member-access
                   node env globals)))
      (if access
          ;; `(Qualify OP DOMAIN)' selects OP from DOMAIN's exported
          ;; operations; the qualifier is a type expression, not a
          ;; coerced value.
          (let* ((op (car access))
                 (op-name (tl-aldor-scope--id-name op))
                 (entry
                  (cl-find op-name
                           (tl-aldor-scope--domain-member-entries
                            (cdr access) env globals)
                           :key (lambda (e)
                                  (tl-aldor-scope--entry-name e)))))
            (tl-aldor-scope--walk-type (nth 2 node) globals env)
            (when entry
              (tl-aldor-scope--annotate op entry)
              (tl-aldor-scope--note-type
               op (tl-aldor-scope--entry-type entry))
              (tl-aldor-scope--note-type
               node (tl-aldor-scope--entry-type entry))))
        ;; Otherwise it is a value qualification/coercion such as
        ;; `nil$Pointer': its static type is the target domain.
        (let* ((target (nth 2 node))
               (expected (tl-aldor-scope--resolve-alias
                          target env globals)))
          (tl-aldor-scope--walk (nth 2 node) env globals)
          (tl-aldor-scope--walk (nth 1 node) env globals expected)
          (when (tl-abn-node-p (nth 1 node) 'Apply)
            (tl-aldor-scope--note-type (nth 1 node) expected))
          (tl-aldor-scope--note-type node expected)))))
   ((memq (car node) '(PretendTo RestrictTo CoerceTo))
    ;; The target type of a coercion is the static type of its value.
    ;; `per [x]' expands to `RestrictTo (bracket x) Rep', where the
    ;; bracket constructor must see the target type (`Record'/`Union'
    ;; through an alias) to lower to that aggregate instead of a Cons
    ;; chain.
    (let* ((target (nth 2 node))
           (expected (tl-aldor-scope--resolve-alias target env globals)))
      (tl-aldor-scope--walk (nth 2 node) env globals)
      (tl-aldor-scope--walk (nth 1 node) env globals expected)
      (when (tl-abn-node-p (nth 1 node) 'Apply)
        ;; The coercion's target type is also the expected type of the
        ;; value it coerces.  An overloaded conversion such as `<< p'
        ;; resolves to the operand whose result matches the target
        ;; (`(<< p) @ Z' selects the machine-integer operation).
        (tl-aldor-scope--note-type (nth 1 node) expected))
      (tl-aldor-scope--note-type node expected)))
   ((eq (car node) 'Assign)
    (let* ((lhs (nth 1 node))
           (rhs (nth 2 node))
           (lhs-type
            (cond
             ((and (tl-abn-node-p lhs 'Declare) (nth 2 lhs))
              (progn (tl-aldor-scope--walk-type (nth 2 lhs) globals env)
                     (nth 2 lhs)))
             ((tl-abn-node-p lhs 'Id)
              (let* ((name (tl-abn-id-name lhs))
                     (entry (and name
                                 (tl-aldor-scope--env-value-entry name env))))
                (and entry (tl-aldor-scope--entry-type entry))))
             ((tl-abn-node-p lhs 'Comma)
              (let* ((rhs-type (tl-aldor-scope--infer-type rhs env globals))
                     (components (tl-aldor-scope--tuple-component-types
                                  rhs-type)))
                (and components
                     (tl-abn-node 'Comma
                                  (mapcar
                                   (lambda (target)
                                     (cond
                                      ((tl-abn-node-p target 'Declare)
                                       (nth 2 target))
                                      (t (or (pop components) 'Nothing))))
                                   (cdr lhs))))))
             (t nil)))
           (type (or (and (not (tl-abn-node-p lhs 'Comma)) lhs-type)
                     (tl-aldor-scope--infer-type rhs env globals lhs-type))))
      (if (tl-abn-node-p lhs 'Comma)
          (let* ((rhs-type (or (tl-aldor-scope--infer-type rhs env globals)
                               (and (tl-abn-node-p type 'Comma) type)))
                 (components (tl-aldor-scope--tuple-component-types rhs-type)))
            (tl-aldor-scope--walk rhs env globals rhs-type)
            (dolist (target (cdr lhs))
              (let* ((decl-p (tl-abn-node-p target 'Declare))
                     (id (if decl-p (nth 1 target) target))
                     (ctype (if decl-p
                                (progn
                                  (tl-aldor-scope--walk-type
                                   (nth 2 target) globals env)
                                  (nth 2 target))
                              (pop components))))
                (when (tl-abn-node-p id 'Id)
                  (cond
                   (decl-p
                    (let ((entry (tl-aldor-scope--entry
                                  (tl-aldor-id-name-safe id)
                                  (tl-abn-id-srcpos id) ctype 'value
                                  tl-aldor-scope--self-domain)))
                      (tl-aldor-scope--annotate id entry)
                      (when ctype (tl-aldor-scope--note-type id ctype))))
                   ((tl-aldor-id-name-safe id)
                    (let ((entry (tl-aldor-scope--entry
                                  (tl-aldor-id-name-safe id)
                                  (tl-abn-id-srcpos id) ctype 'value
                                  tl-aldor-scope--self-domain)))
                      (tl-aldor-scope--annotate id entry)
                      (when ctype (tl-aldor-scope--note-type id ctype))))
                   (t (tl-aldor-scope--walk id env globals ctype))))))
            (when rhs-type
              (tl-aldor-scope--note-type rhs rhs-type)
              (tl-aldor-scope--note-type node rhs-type)))
        (cond
         ((tl-abn-node-p lhs 'Declare)
          (let ((id (nth 1 lhs)))
            (tl-aldor-scope--walk rhs env globals (or lhs-type type))
            (when (tl-abn-node-p id 'Id)
              (let ((entry (tl-aldor-scope--entry
                            (tl-aldor-id-name-safe id)
                            (tl-abn-id-srcpos id) (or lhs-type type)
                            'value tl-aldor-scope--self-domain)))
                (tl-aldor-scope--annotate id entry)
                (when (or lhs-type type)
                  (tl-aldor-scope--note-type id (or lhs-type type)))))))
         ((tl-abn-node-p lhs 'Id)
          (when (tl-aldor-id-name-safe lhs)
            (let* ((entry (or (tl-aldor-scope--env-value-entry
                               (tl-abn-id-name lhs) env)
                              (tl-aldor-scope--entry
                               (tl-abn-id-name lhs)
                               (tl-abn-id-srcpos lhs) type 'value
                               tl-aldor-scope--self-domain))))
              (tl-aldor-scope--annotate lhs entry)
              (when type (tl-aldor-scope--note-type lhs type))))
          (tl-aldor-scope--walk rhs env globals (or lhs-type type)))
         (t
          (tl-aldor-scope--walk lhs env globals)
          (tl-aldor-scope--walk rhs env globals (or lhs-type type)))))
        (when type
          (tl-aldor-scope--note-type rhs type)
          (tl-aldor-scope--note-type node type))))
   ((eq (car node) 'Apply)
    ;; Walk the head and arguments first, then select the overload with
    ;; the actual argument types.  A second pass gives each argument its
    ;; parameter's expected type, which resolves nested literals and
    ;; aggregate brackets.  A non-call application with one Id argument
    ;; is a field/index projection of its receiver expression, or a
    ;; domain member reference `D.op'.
    (let* ((head (nth 1 node))
           (args (cddr node))
           (head-access (tl-aldor-scope--domain-member-access
                         head env globals))
           (direct-access
            (and (null head-access)
                 (tl-aldor-scope--domain-member-access
                  node env globals))))
      (if direct-access
          ;; `(Apply DOMAIN OP)': select a member of DOMAIN, e.g.
          ;; `D.foo' used as a value.
          (let* ((op (car direct-access))
                 (op-name (tl-aldor-scope--id-name op))
                 (entry
                  (cl-find op-name
                           (tl-aldor-scope--domain-member-entries
                            (cdr direct-access) env globals)
                           :key (lambda (e)
                                  (tl-aldor-scope--entry-name e)))))
            (tl-aldor-scope--walk-type (nth 1 node) globals env)
            (when entry
              (tl-aldor-scope--annotate op entry)
              (tl-aldor-scope--note-type
               op (tl-aldor-scope--entry-type entry))
              (tl-aldor-scope--note-type
               node (tl-aldor-scope--entry-type entry))))
        (let* ((selected (tl-aldor-scope--apply-selection
                          node env globals expected))
               (head-name (tl-aldor-scope--id-name head)))
          (tl-aldor-scope--walk head env globals)
          (let* ((receiver-type (and (null selected)
                                     (tl-aldor-scope--infer-type
                                      head env globals)))
                 (field-id (and (null selected)
                                (= (length args) 1)
                                (tl-abn-node-p (car args) 'Id)
                                (car args)))
                 (field-name (and field-id (tl-abn-id-name field-id)))
                 (field-type (and field-id receiver-type
                                  (tl-aldor-scope--projection-field-type
                                   receiver-type field-name env globals))))
            (cond
             ;; `case (x, tag)': the tag names one of the union's
             ;; branches, not a variable in scope.  Bind it to that
             ;; branch declaration so an unresolved-name report does not
             ;; treat a valid branch selector as a missing variable.
             ((and (eq head-name 'case)
                   (= (length args) 2)
                   (tl-abn-node-p (cadr args) 'Id))
              (let* ((recv (car args))
                     (tag (cadr args))
                     (receiving (tl-aldor-scope--resolve-alias
                                 (tl-aldor-scope--infer-type
                                  recv env globals)
                                 env globals))
                     (owner (and (tl-abn-node-p receiving 'Apply)
                                 (eq (tl-aldor-scope--type-head-name
                                      receiving)
                                     'Union)
                                 receiving))
                     (declares
                      (and owner
                           (cl-remove-if-not
                            (lambda (x) (tl-abn-node-p x 'Declare))
                            (cddr owner))))
                     (decl (and declares
                                (cl-find (tl-abn-id-name tag) declares
                                         :key (lambda (d)
                                                (tl-aldor-scope--id-name
                                                 (nth 1 d)))))))
                (tl-aldor-scope--walk recv env globals)
                (if decl
                    (let* ((branch-id (nth 1 decl))
                           (branch-src (tl-abn-id-srcpos branch-id))
                           (branch-type (nth 2 decl))
                           (branch-name (tl-abn-id-name tag))
                           (original
                            (tl-aldor-scope--canonical-syme
                             branch-name branch-src branch-type))
                           (entry
                            (tl-aldor-scope--entry
                             branch-name nil branch-type 'import
                             'Union 'Union branch-type original)))
                      (tl-aldor-scope--annotate tag entry)
                      (tl-aldor-scope--note-type tag branch-type)
                      (tl-aldor-scope--note-type node (tl-abn-id 'Boolean)))
                  (tl-aldor-scope--walk tag env globals))))
             (field-type
              (let* ((ty (tl-aldor-scope--resolve-alias
                          receiver-type env globals))
                     (owner (tl-aldor-scope--type-head-name ty))
                     (entry (tl-aldor-scope--entry
                             field-name (tl-abn-id-srcpos field-id)
                             field-type 'member owner owner)))
                (tl-aldor-scope--annotate field-id entry)
                (tl-aldor-scope--note-type field-id field-type)
                (tl-aldor-scope--note-type node field-type)))
             (t
              (let ((expectations
                     (and (null selected)
                          (tl-abn-node-p head 'Id)
                          (eq (tl-abn-id-name head) 'bracket)
                          (tl-aldor-scope--bracket-arg-expectations
                           expected args env globals))))
                (if expectations
                    (cl-loop for arg in args
                             for et in expectations
                             do (tl-aldor-scope--walk arg env globals et))
                  (dolist (arg args)
                    (tl-aldor-scope--walk arg env globals)))))))
          (when selected
            (let* ((entry (car selected))
                   (subst (cdr selected))
                   (type (tl-aldor-scope--selected-type entry subst))
                   (chain (tl-aldor-scope--arrow-chain type))
                   (params (car chain))
                   (op-id (cond
                           ((tl-abn-node-p head 'Id) head)
                           (head-access (car head-access))
                           (t nil))))
              (when op-id
                (tl-aldor-scope--annotate
                 op-id (tl-aldor-scope--entry
                        (tl-abn-id-name op-id)
                        (tl-aldor-scope--entry-src entry)
                        type (tl-aldor-scope--entry-kind entry)
                        (tl-aldor-scope--entry-domain entry)
                        (tl-aldor-scope--entry-exporter entry)
                        (tl-aldor-scope--entry-exporter-type entry)
                        (tl-aldor-scope--entry-original entry)))
                (tl-aldor-scope--note-type op-id type))
              (cl-loop for arg in args
                       for param in params
                       do (when param
                            (tl-aldor-scope--walk
                             arg env globals
                             (tl-aldor-scope--subst-type
                              param subst))))))
          (unless (tl-aldor-scope--node-type node)
            (tl-aldor-scope--note-type
             node (tl-aldor-scope--infer-apply
                   node env globals expected)))))))
   ((eq (car node) 'If)
    (let* ((test (nth 1 node))
           (local (tl-aldor-scope--collect-expr-assigns
                   test env globals)))
      (tl-aldor-scope--walk test env globals)
      (tl-aldor-scope--walk (nth 2 node) local globals expected)
      (when (nth 3 node)
        (tl-aldor-scope--walk (nth 3 node) local globals expected)))
    (tl-aldor-scope--note-type
     node (tl-aldor-scope--infer-type node env globals expected)))
   ((eq (car node) 'While)
    (let* ((test (nth 1 node))
           (local (tl-aldor-scope--collect-expr-assigns
                   test env globals)))
      (tl-aldor-scope--walk test env globals)
      (tl-aldor-scope--note-type
       node (tl-aldor-scope--infer-type node local globals expected))))
   ((eq (car node) 'Test)
    (tl-aldor-scope--walk (nth 1 node) env globals)
    (tl-aldor-scope--note-type
     node (tl-aldor-scope--infer-type node env globals expected)))
   ((memq (car node) '(Or And))
    (let ((local env))
      (dolist (child (cdr node))
        (tl-aldor-scope--walk child local globals)
        (setq local (tl-aldor-scope--collect-expr-assigns
                     child local globals))))
    (tl-aldor-scope--note-type
     node (tl-aldor-scope--infer-type node env globals expected)))
   ((eq (car node) 'Free)
    (let ((targets (nth 1 node)))
      (if (tl-abn-node-p targets 'Assign)
          (let* ((lhs (nth 1 targets))
                 (rhs (nth 2 targets))
                 (id (if (tl-abn-node-p lhs 'Declare) (nth 1 lhs) lhs))
                 (declared (and (tl-abn-node-p lhs 'Declare)
                                (nth 2 lhs)))
                 (name (and (tl-abn-node-p id 'Id)
                            (tl-abn-id-name id)))
                 (existing (and name
                                (tl-aldor-scope--env-value-entry name env)))
                 (rhs-type (and (not declared)
                                (tl-aldor-scope--infer-type
                                 rhs env globals)))
                 (entry (or existing
                            (and name
                                 (tl-aldor-scope--entry
                                  name (tl-abn-id-srcpos id)
                                  (or declared rhs-type) 'value
                                  tl-aldor-scope--self-domain)))))
            (when declared
              (tl-aldor-scope--walk-type declared globals env))
            (when entry
              (tl-aldor-scope--annotate id entry))
            (when (and entry (or declared rhs-type))
              (tl-aldor-scope--note-type
               id (or declared rhs-type)))
            (tl-aldor-scope--walk rhs env globals (or declared rhs-type))
            (when (and entry (tl-aldor-scope--entry-type entry))
              (tl-aldor-scope--note-type
               targets (tl-aldor-scope--entry-type entry))))
        (dolist (id (if (tl-abn-node-p targets 'Comma)
                        (cdr targets)
                      (list targets)))
          (when (tl-abn-node-p id 'Id)
            (let* ((name (tl-abn-id-name id))
                   (existing (and name
                                  (tl-aldor-scope--value-entry
                                   (tl-aldor-scope--candidate-entries
                                    name env globals)
                                   nil)))
                   (entry (or existing
                              (and name
                                   (tl-aldor-scope--entry
                                    name (tl-abn-id-srcpos id) nil 'value
                                    tl-aldor-scope--self-domain)))))
              (when entry
                (tl-aldor-scope--annotate id entry)))))))
    (tl-aldor-scope--note-type
     node (tl-aldor-scope--infer-type node env globals expected)))
   ((eq (car node) 'Sequence)
    (let ((local env) (last nil))
      ;; Block-scoped imports are visible throughout the block, so bind
      ;; them before walking any child.  Later local definitions still
      ;; shadow an imported name at the point they are introduced.
      (dolist (import (tl-aldor-scope--sequence-imports node))
        (setq local (tl-aldor-scope--extend import local globals)))
      (dolist (child (cdr node))
        (unless (tl-abn-node-p child 'Nothing)
          (setq last child))
        (tl-aldor-scope--walk child local globals
                              (and (eq child last) expected))
        (unless (memq (car-safe child)
                      '(Import ForeignImport Builtin))
          (setq local (tl-aldor-scope--extend child local globals))))
      (tl-aldor-scope--note-type
       node (tl-aldor-scope--infer-type node env globals expected))))
   ((eq (car node) 'Label)
    (tl-aldor-scope--walk (nth 1 node) env globals)
    (tl-aldor-scope--walk (nth 2 node) env globals expected)
    (tl-aldor-scope--note-type
     node (tl-aldor-scope--infer-type node env globals expected)))
   ((eq (car node) 'Where)
    (let ((inner (tl-aldor-scope--extend (nth 1 node) env globals)))
      (tl-aldor-scope--walk (nth 1 node) env globals)
      (tl-aldor-scope--walk (nth 2 node) inner globals expected))
    (tl-aldor-scope--note-type
     node (tl-aldor-scope--infer-type node env globals expected)))
   ((eq (car node) 'Exit)
    ;; `(Exit (Test (Has T CATEGORY)) value)': the value runs only when
    ;; T has the category and may call its names as dynamic methods of
    ;; T.  `CATEGORY' is either a `With' block or a named category
    ;; whose archive exports supply the methods.  Their `%' is T, and
    ;; their exporter is T rather than the category, so the lowering
    ;; keeps the bare dynamic method name.
    (let* ((cond-node (nth 1 node))
           (test (if (tl-abn-node-p cond-node 'Test)
                     (nth 1 cond-node)
                   cond-node))
           (left (and (tl-abn-node-p test 'Has) (nth 1 test)))
           (has (and (tl-abn-node-p test 'Has) (nth 2 test)))
           (left-name (and (tl-abn-node-p left 'Id)
                           (tl-abn-id-name left)))
           (local env))
      (when has
        (dolist
            (entry
             (cond
              ((tl-abn-node-p has 'With)
               (let ((subst (list (cons '% left))))
                 (delq nil
                       (mapcar
                        (lambda (decl)
                          (let ((entry (tl-aldor-scope--binding decl 'import)))
                            (when entry
                              (tl-aldor-scope--entry
                               (nth 0 entry) (nth 1 entry)
                               (tl-aldor-scope--subst-type (nth 2 entry) subst)
                               'import left-name left-name))))
                        (tl-aldor-scope--declares (nth 2 has))))))
              (t
               (let ((head (tl-aldor-scope--type-head-name has)))
                 (when head
                   (mapcar
                    (lambda (entry)
                      (tl-aldor-scope--entry
                       (nth 0 entry) (nth 1 entry) (nth 2 entry)
                       'import (or left-name (nth 4 entry)) left-name))
                    (tl-aldor-scope--instantiate-asy-entries
                     head left env globals)))))))
          (tl-aldor-scope--note-external (car entry))
          (setq local (cons entry local))))
      (setq local (tl-aldor-scope--collect-expr-assigns
                   (nth 1 node) local globals))
      (tl-aldor-scope--walk (nth 1 node) local globals)
      (when (nth 2 node)
        (tl-aldor-scope--walk (nth 2 node) local globals expected)))
    (tl-aldor-scope--note-type
     node (tl-aldor-scope--infer-type node env globals expected)))
   ((eq (car node) 'Repeat)
    ;; A generator binds its variable for the loop body; the type comes
    ;; from the generator's elements (or a literal list's elements).
    ;; A `while' condition can bind a variable used in the body.
    (let ((local env))
      (dolist (iter (nthcdr 2 node))
        (if (tl-abn-node-p iter 'For)
            (setq local (tl-aldor-scope--bind-generator iter local globals))
          (progn
            (tl-aldor-scope--walk iter local globals)
            (setq local (tl-aldor-scope--collect-expr-assigns
                         (if (tl-abn-node-p iter 'While)
                             (nth 1 iter)
                           iter)
                         local globals)))))
      (tl-aldor-scope--walk (nth 1 node) local globals))
    (tl-aldor-scope--note-type
     node (tl-aldor-scope--infer-type node env globals expected)))
   ((eq (car node) 'Collect)
    (let* ((for (nth 2 node))
           (local (if (tl-abn-node-p for 'For)
                      (tl-aldor-scope--bind-generator for env globals)
                    env)))
      (unless (tl-abn-node-p for 'For)
        (tl-aldor-scope--walk for env globals))
      (tl-aldor-scope--walk (nth 1 node) local globals))
    (tl-aldor-scope--note-type
     node (tl-aldor-scope--infer-type node env globals expected)))
   ((memq (car node) '(Import ForeignImport Builtin))
    (let* ((target (nth 2 node))
           (head (and (not (tl-abn-node-p target 'Comma))
                      (tl-aldor-scope--domain-head-name target)))
           (tl-aldor-scope--self-domain
            (or head tl-aldor-scope--self-domain)))
      (when (and target (not (tl-abn-node-p target 'Nothing)))
        (tl-aldor-scope--walk-type target globals env))
      (dolist (decl (tl-aldor-scope--import-declares node))
        (tl-aldor-scope--walk-type (nth 2 decl) globals env)
        (dolist (entry (tl-aldor-scope--declaration-entries decl 'import))
          (dolist (target (tl-aldor-scope--declaration-targets decl))
            (when (eq (tl-aldor-scope--entry-name entry)
                      (tl-aldor-id-name-safe target))
              (tl-aldor-scope--annotate target entry)))))))
   ((eq (car node) 'With)
    ;; The base is a type; the within half declares the domain's
    ;; members and may carry category `default' implementations, whose
    ;; method bodies see those declarations in scope.
    (tl-aldor-scope--walk-type (nth 1 node) globals env)
    (let* ((within (nth 2 node))
           (decls (tl-aldor-scope--declares within))
           (entries
            (apply #'append
                   (mapcar (lambda (decl)
                             (tl-aldor-scope--declaration-entries
                              decl 'member tl-aldor-scope--self-domain))
                           decls)))
           (local (append entries env)))
      (tl-aldor-scope--walk within local globals))
    (tl-aldor-scope--note-type node (tl-aldor-scope--infer-type node env globals expected)))
   ((eq (car node) 'Add)
    ;; `(Add BASE BODY)': BASE, when present, is a domain expression or
    ;; a With of declarations; BODY holds the implementations.
    (tl-aldor-scope--walk (nth 1 node) env globals)
    (tl-aldor-scope--walk (nth 2 node) env globals expected)
    (tl-aldor-scope--note-type node (tl-aldor-scope--infer-type node env globals expected)))
   ((eq (car node) 'Extend)
    (tl-aldor-scope--walk (nth 1 node) env globals)
    (when (nth 2 node)
      (tl-aldor-scope--walk (nth 2 node) env globals))
    (tl-aldor-scope--note-type node (tl-aldor-scope--infer-type node env globals expected)))
   ((eq (car node) 'Inline)
    ;; `inline from D': the library/domain name is a type-level target.
    (when (and (nth 2 node) (not (tl-abn-node-p (nth 2 node) 'Nothing)))
      (tl-aldor-scope--walk-type (nth 2 node) globals env)))
   ((eq (car node) 'Export)
    ;; `export from D': target and declared list are type-level.
    (when (and (nth 2 node) (not (tl-abn-node-p (nth 2 node) 'Nothing)))
      (tl-aldor-scope--walk-type (nth 2 node) globals env))
    (when (and (nth 3 node) (not (tl-abn-node-p (nth 3 node) 'Nothing)))
      (tl-aldor-scope--walk-type (nth 3 node) globals env)))
   ((eq (car node) 'Documented)
    (tl-aldor-scope--walk (nth 1 node) env globals expected))
   ((not (listp (cdr node))) nil)
   (t
    (mapc (lambda (child) (tl-aldor-scope--walk child env globals))
          (cdr node))
    (tl-aldor-scope--note-type
     node (tl-aldor-scope--infer-type node env globals expected)))))

;;; Generators and literal lists

(defun tl-aldor-scope--bracket-apply-p (node)
  "Return non-nil when NODE is a bracket application.
The parser spells `[a, b]' as a call of the reserved name `bracket'."
  (and (tl-abn-node-p node 'Apply)
       (let ((head (nth 1 node)))
         (and (tl-abn-node-p head 'Id)
              (eq (tl-abn-id-name head) 'bracket)))))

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
             (tl-abn-node 'Apply (tl-abn-id 'List) elt))))))

(defun tl-aldor-scope--generator-source-params (gen env globals)
  "Return type substitution of the call producing generator GEN.
The substitution maps the operation's written domain parameters to the
actual argument types resolved under ENV and GLOBALS.  A call whose
result names its parameterized domain without arguments (as `.. '
returns `IntegerSegment') still supplies the domain argument through
the instantiated scheme recorded in the selection substitution."
  (when (tl-abn-node-p gen 'Apply)
    (let* ((head (nth 1 gen))
           (name (tl-aldor-scope--id-name head))
           (args (cddr gen))
           (entries (and name
                         (tl-aldor-scope--candidate-entries name env globals)))
           (arg-types (mapcar (lambda (arg)
                                (tl-aldor-scope--infer-type arg env globals))
                              args))
           (selected (and entries
                          (tl-aldor-scope--select-candidate
                           entries arg-types nil))))
      (when selected
        (let* ((subst (cdr selected))
               (backmap (cdr (assq tl-aldor-scope--instantiated-vars-key
                                   subst)))
               (mapped
                (cl-loop for cell in backmap
                         for fresh = (car cell)
                         for param = (cdr cell)
                         for actual = (assq fresh subst)
                         when actual
                         collect (cons param (cdr actual))))
               (fresh-names (mapcar #'car backmap))
               (direct
                (cl-loop for cell in subst
                         when (and (symbolp (car cell))
                                   (not (memq (car cell)
                                              (list tl-aldor-scope--instantiated-type-key
                                                    tl-aldor-scope--instantiated-vars-key)))
                                   (not (memq (car cell) fresh-names))
                                   (not (assq (car cell) mapped)))
                         collect cell)))
          (append mapped direct))))))

(defun tl-aldor-scope--domain-generator-element (gen ty env globals)
  "Return the element type from a `generator' export matching TY.
GEN is the generator expression supplying a parameterized domain's
arguments when TY names only the domain."
  (let* ((head (tl-aldor-scope--type-head-name ty))
         (params (tl-aldor-scope--domain-params-for head))
         (args (tl-aldor-scope--type-args ty))
         (source-subst
          (and params (null args)
               (tl-aldor-scope--generator-source-params gen env globals)))
         (base-subst
          (cond
           ((and params args)
            (cl-loop for p in params for a in args collect (cons p a)))
           ((and params source-subst)
            (cl-loop for cell in source-subst
                     when (member (car cell) params) collect cell))))
         (entries
          (append
           (mapcar (lambda (pair)
                     (let ((entry (cdr pair))
                           (owner (car pair)))
                       (tl-aldor-scope--entry
                        (car entry) (cadr entry) (cddr entry)
                        'import owner owner)))
                   (and head (tl-aldor-asy-exports-with-domain head)))
           (tl-aldor-scope--candidate-entries 'generator env globals))))
    (catch 'found
      (dolist (entry entries)
        (when (eq (tl-aldor-scope--entry-name entry) 'generator)
          (let ((matched (ignore-errors
                           (tl-aldor-scope--candidate-score
                            entry (list ty) nil))))
            (when matched
              (let* ((matched-subst (cdr matched))
                     (backmap
                      (cdr (assq tl-aldor-scope--instantiated-vars-key
                                 matched-subst)))
                     (fresh-bindings
                      (cl-loop for cell in backmap
                               for fresh = (car cell)
                               for param = (cdr cell)
                               for actual = (assq param base-subst)
                               when actual collect (cons fresh (cdr actual))))
                     (subst (append fresh-bindings base-subst matched-subst))
                     (chain (tl-aldor-scope--arrow-chain
                             (tl-aldor-scope--selected-type entry subst)))
                     (rtype (cdr chain))
                     (rhead (tl-aldor-scope--type-head-name rtype))
                     (rargs (tl-aldor-scope--type-args rtype)))
                (when (and (eq rhead 'Generator) rargs)
                  (throw 'found (car rargs))))))))
      nil)))

(defun tl-aldor-scope--generator-element-type (gen env globals)
  "Return the element type produced by generator GEN under ENV and GLOBALS, or nil."
  (or (tl-aldor-scope--literal-list-type gen env globals)
      (let* ((ty (tl-aldor-scope--unwrap
                  (tl-aldor-scope--infer-type gen env globals)))
             (head (tl-aldor-scope--type-head-name ty))
             (args (tl-aldor-scope--type-args ty)))
        (cond
         ((and (memq head '(List Generator)) args)
          (car args))
         ;; In a parameterized domain body `%' or the domain name alone
         ;; still denotes the applied self type; its first type parameter
         ;; is the element type.
         ((and (memq head '(List Generator))
               (eq head tl-aldor-scope--self-domain))
          (let ((params (tl-aldor-scope--domain-params-for head)))
            (and params (tl-abn-id (car params)))))
         ((and head (not (memq head '(List Generator))))
          (tl-aldor-scope--domain-generator-element
           gen ty env globals))))))

(defun tl-aldor-scope--generator-bindings (lhs gen env globals)
  "Return the scope entries bound by generator LHS over GEN.
A single loop variable receives the generator's element type; a
parenthesised pattern `(k, v)' takes the component types of a tuple
element and binds each component.  ENV and GLOBALS resolve GEN's
element type."
  (let* ((lhs0 (if (tl-abn-node-p lhs 'Free) (nth 1 lhs) lhs))
         (type (tl-aldor-scope--generator-element-type gen env globals))
         (targets (cond
                   ((tl-abn-node-p lhs0 'Comma) (cdr lhs0))
                   ((tl-abn-node-p lhs0 'Id) (list lhs0))
                   (t nil)))
         (components (if (cdr targets)
                         (tl-aldor-scope--tuple-component-types type)
                       nil)))
    (delq nil
          (mapcar
           (lambda (target)
             (let* ((id (if (tl-abn-node-p target 'Declare)
                            (nth 1 target)
                          target))
                    (name (and (tl-abn-node-p id 'Id)
                               (tl-abn-id-name id)))
                    (ctype (cond
                            ((and (tl-abn-node-p target 'Declare)
                                  (nth 2 target))
                             (nth 2 target))
                            (components (pop components))
                            (t type))))
               (and name
                    (tl-aldor-scope--entry
                     name (tl-abn-id-srcpos id) ctype
                     'value tl-aldor-scope--self-domain))))
           targets))))

(defun tl-aldor-scope--collect-env (iter env globals)
  "Return ENV extended with the loop variable bound by For ITER.
This is the side-effect-free counterpart of `--bind-generator' for
type inference before the walk annotates the loop."
  (let* ((lhs0 (nth 1 iter))
         (lhs (if (tl-abn-node-p lhs0 'Free) (nth 1 lhs0) lhs0))
         (gen (nth 2 iter))
         (entries (tl-aldor-scope--generator-bindings
                   lhs gen env globals)))
    (append entries env)))

(defun tl-aldor-scope--generator-targets (lhs)
  "Return the Id targets in a generator LHS pattern."
  (let (out)
    (cl-labels ((walk (n)
                  (when (tl-abn-node-p n 'Id)
                    (push n out))
                  (when (tl-abn-node-p n 'Declare)
                    (walk (nth 1 n)))
                  (when (tl-abn-node-p n 'Comma)
                    (dolist (child (cdr n)) (walk child)))))
      (walk (if (tl-abn-node-p lhs 'Free) (nth 1 lhs) lhs)))
    (nreverse out)))

(defun tl-aldor-scope--bind-generator (iter env globals)
  "Walk the For ITER and return ENV extended with its loop variable.
The generator's element type types every reference to the variable in
the loop body and filter, so a selector such as `l.0' resolves to
`apply$List'.  GLOBALS resolves the type names in ITER."
  (let* ((lhs0 (nth 1 iter))
         (lhs (if (tl-abn-node-p lhs0 'Free) (nth 1 lhs0) lhs0))
         (gen (nth 2 iter))
         (filter (nth 3 iter)))
    (tl-aldor-scope--walk gen env globals)
    (let* ((entries (tl-aldor-scope--generator-bindings
                     lhs gen env globals))
           (local (append entries env))
           (targets (tl-aldor-scope--generator-targets lhs)))
      (dolist (entry entries)
        (let ((id (cl-find-if
                   (lambda (target)
                     (and (eq (tl-aldor-id-name-safe target)
                              (tl-aldor-scope--entry-name entry))
                          (equal (tl-abn-id-srcpos target)
                                 (tl-aldor-scope--entry-src entry))))
                   targets)))
          (when id
            (tl-aldor-scope--annotate id entry)
            (when (tl-aldor-scope--entry-type entry)
              (tl-aldor-scope--note-type
               id (tl-aldor-scope--entry-type entry))))))
      (when filter
        (tl-aldor-scope--walk filter local globals))
      local)))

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
  (let* ((tree (tl-aldor-scope-canonicalize tree))
         (tl-aldor-asy--fricas-p (tl-aldor-scope--fricas-tree-p tree)))
    (setq tl-aldor-scope--node-types (make-hash-table :test #'eq))
    (setq tl-aldor-scope--external-names (make-hash-table :test #'eq))
    (setq tl-aldor-scope--domain-values (make-hash-table :test #'eq))
    (setq tl-aldor-scope--domain-params (make-hash-table :test #'eq))
    (setq tl-aldor-scope--unresolved nil)
    (setq tl-aldor-scope--unresolved-seen (make-hash-table :test #'equal))
    (setq tl-aldor-scope--syme-cache (make-hash-table :test #'equal))
    (setq tl-aldor-scope--entry-cache (make-hash-table :test #'eq))
    (setq tl-aldor-scope--fresh-counter 0)
    (setq tl-aldor-scope--var-subst nil)
    (let* ((tl-aldor-scope--self-domain nil)
           (globals (append (tl-aldor-scope--collect tree nil)
                            (tl-aldor-scope--prelude-entries))))
      (tl-aldor-scope--walk tree globals globals)
      (tl-aldor-scope--compact-tree tree))
    tree))

(provide 'termlisp-aldor-scope)
;;; termlisp-aldor-scope.el ends here
