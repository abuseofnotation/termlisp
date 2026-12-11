;;; termlisp-aldor-scope.el --- written-declaration scope pass for parsed Aldor -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; `aldor -Fabn' annotates every identifier with a syme whose type is
;; the compiler's inferred type.  The in-process parser has only the
;; declarations the user wrote, and the lowering reads those types in
;; five places (see B1 in TODO.md).  This pass recovers the written
;; subset: top-level definitions, parameters and local declarations
;; become a lexical environment, and each Id is annotated with a syme
;; of the same shape the ABN reader produces.  Types are spliced
;; directly instead of through the sefo table, which
;; `tl-abn-syme-type' already understands.
;;
;; What the pass cannot recover stays unannotated on purpose; the
;; built-in compilation path refuses an application whose head has no
;; syme type rather than guessing.

;;; Code:

(require 'cl-lib)
(require 'termlisp-abn)

(defun tl-aldor-scope--id-name (node)
  "Return the name of Id NODE, or nil."
  (and (tl-abn-node-p node 'Id) (tl-abn-id-name node)))

(defun tl-aldor-scope--annotate (id entry)
  "Annotate Id ID with the syme described by ENTRY.
ENTRY is (NAME SRCPOS . TYPE), as the scope tables store it.  A syme
that already carries a type is left alone because the reference
reader's annotations are richer than anything this pass can rebuild; a
name-only syme still gains the written type when one is available."
  (when (tl-abn-node-p id 'Id)
    (let ((syme (tl-abn-id-syme id))
          (type (cddr entry)))
      (cond
       ((null syme)
        (let ((new (list (cons 'name (tl-abn-id-name id)))))
          (let ((srcpos (tl-abn-id-srcpos id)))
            (when srcpos
              (push (cons 'srcpos srcpos) new)))
          (when type
            (push (cons 'type type) new))
          (setcdr id (append (cdr id) (list (cons 'syme new))))))
       ((and type (not (assq 'type syme)))
        (setcdr id
                (mapcar (lambda (ann)
                          (if (eq (car-safe ann) 'syme)
                              (cons 'syme
                                    (append (cdr ann)
                                            (list (cons 'type type))))
                            ann))
                        (cdr id)))))))
  id)

(defun tl-aldor-scope--unwrap (type)
  "Strip Define/Label/Declare wrappers from TYPE."
  (while (memq (car-safe type) '(Define Label Declare))
    (setq type (nth 2 type)))
  type)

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
    (let ((entry (tl-aldor-scope--binding (nth 1 node))))
      (if (and entry (not (assq (car entry) table)))
          (cons entry table)
        table)))
   ((memq (car node) '(With Add Import Export Inline Extend)) table)
   (t table)))

(defun tl-aldor-scope--walk-type (type globals)
  "Annotate the Ids inside type expression TYPE from GLOBALS."
  (cond
   ((not (consp type)) type)
   ((eq (car type) 'Id)
    (tl-aldor-scope--annotate type (assq (tl-abn-id-name type) globals)))
   ((eq (car type) 'Declare)
    (tl-aldor-scope--annotate (nth 1 type)
                              (tl-aldor-scope--binding type))
    (tl-aldor-scope--walk-type (nth 2 type) globals))
   ((not (listp (cdr type))) type)
   (t
    (mapc (lambda (child) (tl-aldor-scope--walk-type child globals))
          (cdr type))))
  type)

(defun tl-aldor-scope--bind-params (params env globals)
  "Annotate PARAMS, resolving types in GLOBALS, and extend ENV with them."
  (dolist (decl params)
    (let ((entry (tl-aldor-scope--binding decl)))
      (when entry
        (tl-aldor-scope--walk-type (nth 2 decl) globals)
        (tl-aldor-scope--annotate (nth 1 decl) entry)
        (push entry env))))
  env)

(defun tl-aldor-scope--extend (node env globals)
  "Extend ENV with the binding NODE introduces, resolving types in GLOBALS."
  (cond
   ((not (consp node)) env)
   ((eq (car node) 'Define)
    (let ((entry (tl-aldor-scope--binding (nth 1 node))))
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
   ((and (tl-abn-node-p node 'Assign)
         (tl-abn-node-p (nth 1 node) 'Declare))
    (let ((entry (tl-aldor-scope--binding (nth 1 node))))
      (if entry (cons entry env) env)))
   (t env)))

(defun tl-aldor-scope--walk (node env globals)
  "Annotate NODE with the lexical ENV and file-scope GLOBALS."
  (cond
   ((not (consp node)) nil)
   ((eq (car node) 'Id)
    (tl-aldor-scope--annotate node (assq (tl-abn-id-name node) env)))
   ((eq (car node) 'Declare)
    (tl-aldor-scope--walk-type (nth 2 node) globals)
    (tl-aldor-scope--annotate
     (nth 1 node) (tl-aldor-scope--binding node)))
   ((eq (car node) 'Define)
    (let* ((decl (nth 1 node))
           (entry (tl-aldor-scope--binding decl))
           (type (and (tl-abn-node-p decl 'Declare) (nth 2 decl)))
           (body-env env))
      (when entry
        (tl-aldor-scope--annotate (nth 1 decl) entry)
        (setq body-env (cons entry body-env)))
      (when type
        (tl-aldor-scope--walk-type type globals)
        (setq body-env
              (tl-aldor-scope--bind-params
               (tl-aldor-scope--params type) body-env globals)))
      (tl-aldor-scope--walk (nth 2 node) body-env globals)))
   ((eq (car node) 'Lambda)
    (let* ((params (nth 1 node))
           (decls (cond ((tl-abn-node-p params 'Comma) (cdr params))
                        ((tl-abn-node-p params 'Declare) (list params))
                        (t nil)))
           (body-env (tl-aldor-scope--bind-params decls env globals)))
      (tl-aldor-scope--walk (nth 2 node) env globals)
      (tl-aldor-scope--walk (nth 3 node) body-env globals)))
   ((eq (car node) 'Sequence)
    (let ((local env))
      (dolist (child (cdr node))
        (tl-aldor-scope--walk child local globals)
        (setq local (tl-aldor-scope--extend child local globals)))))
   ((eq (car node) 'Label)
    (tl-aldor-scope--walk (nth 1 node) env globals)
    (tl-aldor-scope--walk (nth 2 node) env globals))
   ((memq (car node) '(With Add Import Export Inline Extend))
    ;; Type-level bodies have their own operation scopes.
    nil)
   ((eq (car node) 'Documented)
    (tl-aldor-scope--walk (nth 1 node) env globals))
   ((not (listp (cdr node))) nil)
   (t
    (mapc (lambda (child) (tl-aldor-scope--walk child env globals))
          (cdr node)))))

;;;###autoload
(defun tl-aldor-scope-annotate (tree)
  "Return TREE with written-declaration symes spliced into its Ids.
This is the parser-only substitute for the reference compiler's
inferred annotations.  Recoverable types come from `Define',
`Declare' and arrow parameters; an Id with no written declaration is
left without a type so the caller can refuse it instead of guessing."
  (let ((globals (tl-aldor-scope--collect tree nil)))
    (tl-aldor-scope--walk tree globals globals)
    tree))

(provide 'termlisp-aldor-scope)
;;; termlisp-aldor-scope.el ends here
