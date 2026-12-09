;;; termlisp-machine.el --- Runtime objects and value helpers -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; Runtime values are: atoms (symbol/number/string), constructor values
;; (a symbol for nullary, or a list `(Con field...)'), closures, function
;; objects, partial applications, and thunks.  Constructor fields are
;; stored as thunks (lazy).

;;; Code:

(require 'cl-lib)
(require 'termlisp-base)

(defvar termlisp--current-env nil
  "Dynamically bound evaluation context during `tl-run'.
Defined in termlisp-eval.el.")

(cl-defstruct (tl-thunk (:constructor tl-make-thunk--raw (expr env ctx)))
  expr env ctx (forced-p nil) (value nil) (busy-p nil))

(defun tl-make-thunk (expr env)
  "Create a thunk for EXPR in ENV, capturing the current eval context."
  (tl-make-thunk--raw expr env termlisp--current-env))

(cl-defstruct (tl-closure (:constructor tl-make-closure (params body env)))
  params body env)

(cl-defstruct (tl-function (:constructor tl-make-function (clauses)))
  clauses)

(cl-defstruct (tl-partial (:constructor tl-make-partial (fv args)))
  fv args)

(defvar tl-identity-value-predicates
  (list #'tl-closure-p #'tl-function-p #'tl-partial-p)
  "Predicates for values compared by identity rather than structurally.
A procedure has no printable shape to compare: its body, its lexical
environment and its argument thunks are not the value.  Two closures
are therefore equal only when they are the same object, while data --
including a cons that happens to hold a closure -- still compares
structurally.  Each file that defines a procedure representation adds
its predicate here, the way `tl-value-printers' collects shapes.")

(defun tl-identity-value-p (v)
  "Return non-nil when V is a procedure compared by identity."
  (catch 'tl-identity-value
    (dolist (predicate tl-identity-value-predicates)
      (when (funcall predicate v)
        (throw 'tl-identity-value t)))
    nil))

(defun tl-value-equal (a b force)
  "Compare runtime values A and B structurally, forcing thunks with FORCE.
Data compares by structure, but a procedure (see
`tl-identity-value-predicates') compares by identity: two distinct
closures are not equal even when their bodies look alike."
  (let ((work (list (cons a b))) (ok t))
    (while (and work ok)
      (let* ((pair (pop work))
             (x (funcall force (car pair)))
             (y (funcall force (cdr pair))))
        (cond
         ((or (tl-identity-value-p x) (tl-identity-value-p y))
          (unless (eq x y) (setq ok nil)))
         ((and (consp x) (consp y))
          (push (cons (car x) (car y)) work)
          (push (cons (cdr x) (cdr y)) work))
         ((or (consp x) (consp y)) (setq ok nil))
         ((equal x y))
         (t (setq ok nil)))))
    ok))

(defun tl-true-value-p (v)
  "Return non-nil if V is the boolean constructor `True'."
  (eq v 'True))

(defun tl-lookup (name env)
  "Look up NAME in local ENV, then in the current environment's globals."
  (or (assq name env)
      (assq name (tl-env-globals termlisp--current-env))))

(provide 'termlisp-machine)
;;; termlisp-machine.el ends here
