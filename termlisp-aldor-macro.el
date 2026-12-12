;;; termlisp-aldor-macro.el --- macro expansion for parsed Aldor -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; The reference compiler expands macros in `macex.c' before `abNormal'
;; writes `-Fap' and before `-Fabn' annotates a tree.  The parser builds
;; the unexpanded shapes (`Macro', `MDefine', `MLambda'), so this pass
;; mirrors `macex.c': it walks a tree in source order, removes macro
;; definitions, and substitutes a definition at each use site.
;;
;; A macro definition is body-like (`macro m == e') or lambda-like
;; (`macro f(a) == e').  Lambda parameters are alpha-converted when the
;; definition is seen, exactly as `macMLambda' does, so substituting an
;; argument cannot capture a binder that already existed in the body.
;; The walker keeps a stack of definition frames: `define', `lambda',
;; `with' and `add' open a frame, `sequence' does not, and a `where'
;; expression leaks the macros it defines just as `macWhere' does.
;;
;; A macro whose body mentions itself is refused with a positioned
;; parse error instead of looping.

;;; Code:

(require 'cl-lib)
(require 'termlisp-abn)
(require 'termlisp-source)

(defvar tl-aldor-macro--scopes nil
  "Stack of macro-definition frames while expanding.
Each frame is an alist mapping a name symbol to a plist with `:kind',
`:params' and `:body'.")

(defvar tl-aldor-macro--active nil
  "Names currently being expanded, outermost first.")

(defvar tl-aldor-macro--fresh 0
  "Counter for alpha-conversion symbols.")

(defun tl-aldor-macro--error (node format-string &rest args)
  "Signal a parse error about NODE with FORMAT-STRING and ARGS."
  (let ((pos (and (consp node) (tl-abn-id-srcpos node))))
    (signal 'termlisp-parse-error
            (list (format "Macro expansion%s: %s"
                          (if pos
                              (format " at %s" (tl-source-position-string pos))
                            "")
                          (apply #'format format-string args))))))

(defun tl-aldor-macro--lookup (name)
  "Return the macro entry for NAME in the current scopes, or nil."
  (let ((frames tl-aldor-macro--scopes)
        found)
    (while (and frames (not found))
      (setq found (assq name (car frames))
            frames (cdr frames)))
    (cdr found)))

(defun tl-aldor-macro--define (name entry)
  "Add macro ENTRY under NAME to the innermost frame."
  (when (and name tl-aldor-macro--scopes)
    (push (cons name entry) (car tl-aldor-macro--scopes))))

(defun tl-aldor-macro--fresh-name ()
  "Return a fresh symbol for alpha-conversion."
  (setq tl-aldor-macro--fresh (1+ tl-aldor-macro--fresh))
  (make-symbol (format "tl-macro-%d" tl-aldor-macro--fresh)))

(defun tl-aldor-macro--param-name (param)
  "Return the name symbol of PARAM, which may be an Id or a Declare."
  (cond
   ((tl-abn-node-p param 'Id) (tl-abn-id-name param))
   ((tl-abn-node-p param 'Declare)
    (tl-aldor-macro--param-name (nth 1 param)))
   (t nil)))

(defun tl-aldor-macro--param-names (params)
  "Return the name list of PARAMS, a Comma/Declare/Id or list."
  (cond
   ((not params) nil)
   ((or (tl-abn-node-p params 'Comma))
    (mapcar #'tl-aldor-macro--param-name (cdr params)))
   ((consp params)
    (mapcar (lambda (param)
              (if (and (consp param)
                       (memq (car param) '(Id Declare)))
                  (tl-aldor-macro--param-name param)
                param))
            params))
   (t nil)))

(defun tl-aldor-macro--subst (node name replacement)
  "Return NODE with every Id named NAME replaced by REPLACEMENT.
Annotation pairs are copied; the replacement itself is copied so a
caller can mutate the result without sharing structure with an
argument."
  (cond
   ((not (consp node)) node)
   ((eq (car node) 'Id)
    (if (eq (tl-abn-id-name node) name)
        (copy-tree replacement)
      node))
   ((not (listp (cdr node))) node)
   (t (cons (car node)
            (mapcar (lambda (child)
                      (tl-aldor-macro--subst child name replacement))
                    (cdr node))))))

(defun tl-aldor-macro--rename (node old new)
  "Rename every Id named OLD to NEW in NODE, keeping its annotations.
This is the alpha conversion `abSubSymbol' performs, which changes the
symbol cell of an Id rather than replacing the node."
  (cond
   ((not (consp node)) node)
   ((eq (car node) 'Id)
    (if (eq (tl-abn-id-name node) old)
        (tl-abn-annotate node 'name new)
      node))
   ((not (listp (cdr node))) node)
   (t (cons (car node)
            (mapcar (lambda (child)
                      (tl-aldor-macro--rename child old new))
                    (cdr node))))))

(defun tl-aldor-macro--substitute (node renames)
  "Apply RENAMES, an alist of old . new, to the Ids in NODE."
  (let ((out node))
    (dolist (pair renames)
      (setq out (tl-aldor-macro--rename out (car pair) (cdr pair))))
    out))

(defun tl-aldor-macro--rename-params (params body)
  "Return (NEW-PARAMS . NEW-BODY) with PARAMS renamed freshly in BODY.
This is the alpha-conversion `macMLambda' performs when a parameterized
macro is defined."
  (let ((renames nil)
        (new-params nil))
    (dolist (param (tl-aldor-macro--param-names params))
      (let ((fresh (tl-aldor-macro--fresh-name)))
        (push (cons param fresh) renames)
        (push fresh new-params)))
    (setq renames (nreverse renames)
          new-params (nreverse new-params))
    (let ((new-body (tl-aldor-macro--substitute (copy-tree body) renames))
          (comma (tl-abn-node 'Comma)))
      (dolist (name new-params)
        (setq comma (append comma (list (tl-abn-id name)))))
      (cons comma new-body))))

(defun tl-aldor-macro--expand-mlambda (node)
  "Alpha-convert and expand the MLambda NODE.
The body is expanded in its own macro frame, as `macMLambda' does, so
definitions made in the body do not leak to the enclosing scope."
  (let* ((params (nth 1 node))
         (body (nth 2 node))
         (renamed (tl-aldor-macro--rename-params params body))
         (new-params (car renamed))
         (new-body (cdr renamed)))
    (push nil tl-aldor-macro--scopes)
    (unwind-protect
        (tl-abn-node 'MLambda new-params
                     (tl-aldor-macro--expand new-body))
      (pop tl-aldor-macro--scopes))))

(defun tl-aldor-macro--apply-params (args)
  "Return the argument list ARGS as a Comma parameter list.
`abnMLambda' wraps a single parameter in a singleton Comma."
  (if (and (= (length args) 1)
           (tl-abn-node-p (car args) 'Comma))
      (car args)
    (apply #'tl-abn-node 'Comma args)))

(defun tl-aldor-macro--behead (lhs rhs)
  "Normalise the left-hand side LHS of an MDefine against RHS.
This is `abnMDefine'/`abnMLambda': a `Declare' loses its type, and
each curried application beheads into a nested MLambda.  Return
\(NORMALISED-LHS . NORMALISED-RHS)."
  (when (tl-abn-node-p lhs 'Declare)
    (setq lhs (nth 1 lhs)))
  (while (tl-abn-node-p lhs 'Apply)
    (setq rhs (tl-abn-node 'MLambda
                           (tl-aldor-macro--apply-params (cddr lhs))
                           rhs)
          lhs (nth 1 lhs)))
  (cons lhs rhs))

(defun tl-aldor-macro--expand-mdefine (node)
  "Expand and install the macro definition NODE, returning Nothing."
  (let* ((parts (tl-aldor-macro--behead (nth 1 node) (nth 2 node)))
         (lhs (car parts))
         (name (and (tl-abn-node-p lhs 'Id) (tl-abn-id-name lhs)))
         (raw (cdr parts))
         (body (tl-aldor-macro--expand (copy-tree raw))))
    (cond
     ((null name)
      (tl-aldor-macro--error node "macro definition without a name"))
     ((tl-abn-node-p body 'MLambda)
      (tl-aldor-macro--define
       name (list :kind 'lambda :name name
                  :params (nth 1 body) :body (nth 2 body))))
     (t
      (tl-aldor-macro--define
       name (list :kind 'body :name name :body body))))
    (tl-abn-node 'Nothing)))

(defun tl-aldor-macro--expand-id (node)
  "Expand the use NODE when it names a macro."
  (let* ((name (tl-abn-id-name node))
         (entry (and name (tl-aldor-macro--lookup name))))
    (if (null entry)
        node
      (when (memq name tl-aldor-macro--active)
        (tl-aldor-macro--error
         node "macro |%s| expands to itself" name))
      (let ((tl-aldor-macro--active
             (cons name tl-aldor-macro--active)))
        (if (eq (plist-get entry :kind) 'lambda)
            ;; A parameterized macro used without an argument expands to
            ;; its lambda value; `expand-apply' consumes it next.
            (tl-aldor-macro--expand
             (copy-tree (tl-abn-node 'MLambda
                                     (plist-get entry :params)
                                     (plist-get entry :body))))
          (tl-aldor-macro--expand
           (copy-tree (plist-get entry :body))))))))

(defun tl-aldor-macro--apply (mlambda args node)
  "Apply macro lambda MLAMBDA to ARGS at use site NODE."
  (let* ((params (tl-aldor-macro--param-names (nth 1 mlambda)))
         (body (nth 2 mlambda)))
    (unless (= (length params) (length args))
      (tl-aldor-macro--error
       node "macro expected %d argument%s, got %d"
       (length params) (if (= 1 (length params)) "" "s") (length args)))
    (let ((expanded (copy-tree body)))
      (cl-loop for param in params
               for arg in args
               do (setq expanded
                        (tl-aldor-macro--subst expanded param arg)))
      (tl-aldor-macro--expand expanded))))

(defun tl-aldor-macro--expand-apply (node)
  "Expand the application NODE, applying a macro lambda when present."
  (let* ((op (tl-aldor-macro--expand (nth 1 node)))
         (args (mapcar #'tl-aldor-macro--expand (cddr node))))
    (if (tl-abn-node-p op 'MLambda)
        (tl-aldor-macro--apply op args node)
      (cons 'Apply (cons op args)))))

(defun tl-aldor-macro--expand-where (node)
  "Expand the Where NODE with `macWhere' scoping.
Macros defined in the context are visible in the expression; macros
defined in the expression are added to the surrounding frame."
  (let ((context (nth 1 node))
        (expr (nth 2 node)))
    (push nil tl-aldor-macro--scopes)
    (setq context (tl-aldor-macro--expand context))
    (push nil tl-aldor-macro--scopes)
    (setq expr (tl-aldor-macro--expand expr))
    (let ((leaked (car tl-aldor-macro--scopes)))
      (pop tl-aldor-macro--scopes)
      (pop tl-aldor-macro--scopes)
      (when (and leaked tl-aldor-macro--scopes)
        (setcar tl-aldor-macro--scopes
                (append leaked (car tl-aldor-macro--scopes)))))
    (tl-abn-node 'Where context expr)))

(defun tl-aldor-macro--expand-scoped (node)
  "Expand NODE inside a fresh macro frame."
  (push nil tl-aldor-macro--scopes)
  (unwind-protect
      (let ((children (mapcar #'tl-aldor-macro--expand (cdr node))))
        (cons (car node) children))
    (pop tl-aldor-macro--scopes)))

(defun tl-aldor-macro--expand (node)
  "Return NODE with macros expanded and definitions replaced by Nothing."
  (cond
   ((not (consp node)) node)
   ((eq (car node) 'MDefine) (tl-aldor-macro--expand-mdefine node))
   ((eq (car node) 'MLambda) (tl-aldor-macro--expand-mlambda node))
   ((eq (car node) 'Macro)
    ;; A `Macro' that survived the parser's normalisation has an
    ;; unrepresentable body; `macMacro' removes it.
    (tl-abn-node 'Nothing))
   ((eq (car node) 'Id) (tl-aldor-macro--expand-id node))
   ((eq (car node) 'Apply) (tl-aldor-macro--expand-apply node))
   ((eq (car node) 'Where) (tl-aldor-macro--expand-where node))
   ((eq (car node) 'Sequence)
    (cons 'Sequence
          (mapcar #'tl-aldor-macro--expand (cdr node))))
   ((memq (car node) '(Define Lambda With Add))
    (tl-aldor-macro--expand-scoped node))
   ((eq (car node) 'Declare)
    (cons 'Declare
          (mapcar #'tl-aldor-macro--expand (cdr node))))
   ((not (listp (cdr node))) node)
   (t (cons (car node)
            (mapcar #'tl-aldor-macro--expand (cdr node))))))

;;;###autoload
(defun tl-aldor-macro-expand (tree)
  "Return TREE with Aldor macros expanded.
Macro definitions become `Nothing' nodes, exactly as `macEx' leaves
them, and each use is replaced by the expanded body.  A self-recursive
macro signals `termlisp-parse-error' with its source position."
  (let ((tl-aldor-macro--scopes (list nil))
        (tl-aldor-macro--active nil)
        (tl-aldor-macro--fresh 0))
    (tl-aldor-macro--expand tree)))

(provide 'termlisp-aldor-macro)
;;; termlisp-aldor-macro.el ends here
