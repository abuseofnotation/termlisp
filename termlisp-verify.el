;;; termlisp-verify.el --- Independent checks on the termlisp IR -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; A second, front-end-independent look at the intermediate
;; representation before it is emitted.  The Aldor lowering builds IR
;; by substitution and rewriting, so a mistake there can produce a
;; form that is still readable Lisp but calls a name nobody defines,
;; passes the wrong number of arguments, writes an unbound variable,
;; builds a constructor with the wrong number of fields, or leaves a
;; `Break' outside its loop.  `tl-verify-program' walks the forms and
;; reports the first such defect as a `termlisp-verify-error'.
;;
;; The check is deliberately conservative: a name the host already
;; binds (`fboundp' or a special form) is accepted as built in, and a
;; call through a local variable is not checked for arity.  Positions
;; are optional; when the caller supplies a table from a definition
;; name to an Aldor (FILE LINE COL) position, every error names it.

;;; Code:

(require 'cl-lib)
(require 'termlisp-base)

(define-error 'termlisp-verify-error "Term-lisp IR verification error"
  'termlisp-error)

(defconst tl-verify--builtins
  '(and or not eq neq first rest empty?
    ListFirst ListRest ListEmpty
    zero? even? odd? quo
    Record Union Field FieldSet UnionCase
    ApplyTuple NewArray ArrayRef ArraySet NewRef ListToVector
    Seq Let While Setq Catch Break Iterate Throw
    UnwindProtect Delay Force memq
    if lambda quote %guard)
  "IR heads that are neither user definitions nor host functions.")

(defconst tl-verify--loop-tags '(tl-loop-break tl-loop-next)
  "Catch tags that delimit a lowered loop.")

(defvar tl-verify-externals nil
  "Hash table of function names supplied by an imported archive.
A caller that lowers against a library the front end does not link
binds this around `tl-verify-program'; a name in the table is accepted
as a call target with unknown arity, the way an external declaration
is.")

(defun tl-verify--position (name positions)
  "Return the (FILE LINE COL) position recorded for NAME in POSITIONS."
  (when positions
    (if (hash-table-p positions)
        (gethash name positions)
      (cdr (assoc name positions)))))

(defun tl-verify--position-string (pos)
  "Format POS as `FILE:LINE:COL', or nil when POS is absent."
  (when pos
    (format "%s:%s:%s" (nth 0 pos) (nth 1 pos) (nth 2 pos))))

(defun tl-verify--fail (message pos)
  "Signal a `termlisp-verify-error' for MESSAGE at POS."
  (signal 'termlisp-verify-error
          (list (if pos
                    (format "%s: %s" (tl-verify--position-string pos) message)
                  message))))

(defun tl-verify--pattern-vars (pat acc)
  "Collect the variables bound by pattern PAT onto ACC."
  (cond
   ((null pat) acc)
   ((symbolp pat) (cons pat acc))
   ((consp pat)
    (if (memq (car pat) '(:literal :code :dot))
        acc
      (tl-verify--pattern-vars (cdr pat) acc)))
   (t acc)))

(defun tl-verify--params (params)
  "Return (VARS . ARITY) for a definition or lambda PARAMS."
  (let ((items (cond ((null params) nil)
                     ((and (consp params) (eq (car params) :rest))
                      (list params))
                     ((and (consp params) (memq (car params) '(:list :dot)))
                      (list params))
                     (t (if (listp params) params (list params))))))
    (cons (apply #'append
                 (mapcar (lambda (p) (tl-verify--pattern-vars p nil)) items))
          (if (and (consp items) (eq (car (last items)) :rest))
              (1- (length items))
            (length items)))))

(defun tl-verify--arity-accepts-p (arity n)
  "Return non-nil when a declaration ARITY accepts N arguments.
ARITY is an integer, or `(:rest MIN)' for a variadic clause."
  (if (consp arity)
      (>= n (cadr arity))
    (= n arity)))

(cl-defstruct (tl-verify-ctx (:constructor tl-verify-ctx--make))
  functions constructors values positions)

(defun tl-verify--collect (forms ctx)
  "Record the declarations of FORMS in CTX."
  (dolist (form forms)
    (pcase form
      (`(datatype ,_ . ,ctors)
       (dolist (ctor ctors)
         (when (consp ctor)
           (puthash (car ctor)
                    (length (cdr ctor))
                    (tl-verify-ctx-constructors ctx)))))
      (`(define (,name . ,params) ,_)
       (push (if (and (consp params) (eq (car (last params)) :rest))
                 (list :rest (1- (length params)))
               (length params))
             (gethash name (tl-verify-ctx-functions ctx))))
      (`(define ,name ,value)
       (if (and (consp value) (eq (car value) 'lambda))
           (push (length (nth 1 value))
                 (gethash name (tl-verify-ctx-functions ctx)))
         (puthash name t (tl-verify-ctx-values ctx))))
      (_ nil))))

(defun tl-verify--known-function-p (name ctx)
  "Return non-nil when NAME is a function of the program or the host.
CTX records the program's definitions and constructors."
  (or (gethash name (tl-verify-ctx-functions ctx))
      (gethash name (tl-verify-ctx-constructors ctx))
      (and tl-verify-externals (gethash name tl-verify-externals))
      (memq name tl-verify--builtins)
      (fboundp name)
      (special-form-p name)))

(defun tl-verify--check-call (expr env loop ctx pos)
  "Verify the call EXPR in ENV at loop depth LOOP.
CTX holds the program's declarations and POS its source position."
  (let ((head (car expr))
        (args (cdr expr)))
    (cond
     ((not (symbolp head))
      ;; A computed callee: check its expression and the arguments.
      (tl-verify--walk head env loop ctx pos)
      (dolist (arg args) (tl-verify--walk arg env loop ctx pos)))
     ((memq head env)
      ;; A local function value; its arity is not known statically.
      (dolist (arg args) (tl-verify--walk arg env loop ctx pos)))
     ((gethash head (tl-verify-ctx-constructors ctx))
      (let ((arity (gethash head (tl-verify-ctx-constructors ctx))))
        (unless (= (length args) arity)
          (tl-verify--fail
           (format "constructor %s expects %d field%s, got %d"
                   head arity (if (= arity 1) "" "s") (length args))
           pos)))
      (dolist (arg args) (tl-verify--walk arg env loop ctx pos)))
     ((gethash head (tl-verify-ctx-functions ctx))
      (let ((arities (gethash head (tl-verify-ctx-functions ctx))))
        (unless (cl-some (lambda (a) (tl-verify--arity-accepts-p a (length args)))
                         arities)
          (tl-verify--fail
           (format "wrong number of arguments to %s (got %d, expected %s)"
                   head (length args)
                   (mapconcat (lambda (a)
                                (if (consp a)
                                    (format "at least %d" (cadr a))
                                  (number-to-string a)))
                              (delete-dups (copy-sequence arities))
                              " or "))
           pos)))
      (dolist (arg args) (tl-verify--walk arg env loop ctx pos)))
     ((tl-verify--known-function-p head ctx)
      (dolist (arg args) (tl-verify--walk arg env loop ctx pos)))
     (t
      (tl-verify--fail (format "call to undefined function %s" head) pos)))))

(defun tl-verify--walk (expr env loop ctx pos)
  "Verify EXPR in ENV at loop depth LOOP.
CTX holds the program's declarations and POS its source position."
  (cond
   ((atom expr) nil)
   ((eq (car expr) 'quote) nil)
   ((eq (car expr) '%guard)
    (tl-verify--walk (nth 1 expr) env loop ctx pos)
    (tl-verify--walk (nth 2 expr) env loop ctx pos))
   ((eq (car expr) 'if)
    (unless (= (length expr) 4)
      (tl-verify--fail "if expects three arguments" pos))
    (dolist (part (cdr expr))
      (tl-verify--walk part env loop ctx pos)))
   ((eq (car expr) 'lambda)
    (let* ((p (tl-verify--params (nth 1 expr)))
           (env1 (append (car p) env)))
      (dolist (body (cddr expr))
        (tl-verify--walk body env1 loop ctx pos))))
   ((eq (car expr) 'Let)
    (let ((env1 env))
      (dolist (binding (nth 1 expr))
        (unless (and (consp binding) (= (length binding) 2)
                     (symbolp (car binding)))
          (tl-verify--fail (format "bad Let binding %S" binding) pos))
        (tl-verify--walk (nth 1 binding) env1 loop ctx pos)
        (push (car binding) env1))
      (dolist (body (cddr expr))
        (tl-verify--walk body env1 loop ctx pos))))
   ((eq (car expr) 'While)
    (tl-verify--walk (nth 1 expr) env loop ctx pos)
    (dolist (body (cddr expr))
      (tl-verify--walk body env (1+ loop) ctx pos)))
   ((eq (car expr) 'Setq)
    (unless (and (= (length expr) 3) (symbolp (nth 1 expr)))
      (tl-verify--fail (format "bad Setq %S" expr) pos))
    (unless (or (memq (nth 1 expr) env)
                (gethash (nth 1 expr) (tl-verify-ctx-functions ctx))
                (gethash (nth 1 expr) (tl-verify-ctx-values ctx)))
      (tl-verify--fail (format "Setq of unbound variable %s" (nth 1 expr))
                       pos))
    (tl-verify--walk (nth 2 expr) env loop ctx pos))
   ((eq (car expr) 'Catch)
    (unless (and (= (length expr) 3) (symbolp (nth 1 expr)))
      (tl-verify--fail (format "bad Catch %S" expr) pos))
    (tl-verify--walk (nth 2 expr) env
                     (if (memq (nth 1 expr) tl-verify--loop-tags)
                         (1+ loop)
                       loop)
                     ctx pos))
   ((memq (car expr) '(Break Iterate))
    (unless (= (length expr) 1)
      (tl-verify--fail (format "bad %s %S" (car expr) expr) pos))
    (when (zerop loop)
      (tl-verify--fail (format "%s outside a loop" (car expr)) pos)))
   ((eq (car expr) 'Throw)
    (unless (and (= (length expr) 3) (symbolp (nth 1 expr)))
      (tl-verify--fail (format "bad Throw %S" expr) pos))
    (tl-verify--walk (nth 2 expr) env loop ctx pos))
   ((eq (car expr) 'UnwindProtect)
    (unless (= (length expr) 3)
      (tl-verify--fail (format "bad UnwindProtect %S" expr) pos))
    (tl-verify--walk (nth 1 expr) env loop ctx pos)
    (tl-verify--walk (nth 2 expr) env loop ctx pos))
   ((memq (car expr) '(Delay Force))
    (unless (= (length expr) 2)
      (tl-verify--fail (format "bad %s %S" (car expr) expr) pos))
    (tl-verify--walk (nth 1 expr) env loop ctx pos))
   ((eq (car expr) 'Seq)
    (dolist (body (cdr expr))
      (tl-verify--walk body env loop ctx pos)))
   (t
    (tl-verify--check-call expr env loop ctx pos))))

(defun tl-verify-program (forms &optional positions)
  "Verify the termlisp IR FORMS and return them unchanged.
POSITIONS optionally maps a top-level definition name to an Aldor
\(FILE LINE COL) position; errors quote it.  Signals
`termlisp-verify-error' for the first defect found."
  (let ((ctx (tl-verify-ctx--make
              :functions (make-hash-table :test #'eq)
              :constructors (make-hash-table :test #'eq)
              :values (make-hash-table :test #'eq)
              :positions positions)))
    (puthash 'Nil 0 (tl-verify-ctx-constructors ctx))
    (puthash 'Cons 2 (tl-verify-ctx-constructors ctx))
    (tl-verify--collect forms ctx)
    (dolist (form forms)
      (let* ((name (and (consp form) (eq (car form) 'define)
                        (let ((target (nth 1 form)))
                          (if (consp target) (car target) target))))
             (pos (tl-verify--position name positions)))
        (pcase form
          (`(define (,_ . ,params) ,body)
           (let* ((p (tl-verify--params params))
                  (env (car p)))
             (tl-verify--walk body env 0 ctx pos)))
          (`(define ,_ ,body)
           (tl-verify--walk body nil 0 ctx pos))
          (_ nil))))
    forms))

(provide 'termlisp-verify)
;;; termlisp-verify.el ends here
