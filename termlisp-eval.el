;;; termlisp-eval.el --- Evaluator -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; CEK-style evaluator.  Function application and forcing a variable-bound
;; thunk are tail steps in the driver loop (TCO); arguments become memoized
;; thunks forced on demand (laziness).

;;; Code:

(require 'cl-lib)
(require 'termlisp-base)
(require 'termlisp-reader)
(require 'termlisp-machine)
(require 'termlisp-pattern)
(require 'termlisp-builtins)
(require 'termlisp-types)
(require 'termlisp-elaborate)
;; The builtin type schemes (`seq', `first', ...) register themselves
;; when `termlisp-ir-types' loads, and this is the layer that needs
;; them: `tl-typecheck-form' falls back to that table for any global the
;; environment does not define, and `termlisp-load-prelude' walks the
;; prelude -- which calls `seq' -- through this module's `:type-check'
;; path.  Requiring it from the umbrella alone is what let a fresh image
;; with `termlisp-load' alone die of "Unknown symbol: seq".
(require 'termlisp-ir-types)
;; The unifier reduces types through this module's `tl-nbe-reduce'
;; whenever two types match nothing structurally.  Requiring it here (and
;; not from `termlisp-graph-unify', which it depends on) is what keeps the
;; dependency pointing the right way: the unifier declares a hook, the
;; layer that owns an evaluator fills it in.
(require 'termlisp-nbe)
;; The rewrite gate in this module is where a clause pays for the two
;; obligations a value verdict cannot speak for: `tl-kind-preserve-check'
;; asks whether the rule preserves the kinds of the types it could be
;; unfolded inside, and the locality trial runs the rule through
;; `tl-dpo-normalize'.  Both are kind-level questions, and kinds is
;; where their checker lives; the dependency is acyclic (kinds needs
;; only `termlisp-types').
(require 'termlisp-kinds)

(define-error 'termlisp-hole "Unsolved goal")
;; Inheriting from `error' and not from `termlisp-type-error' is
;; deliberate: a hole is not a mistake in the program, it is the program
;; asking a question, and a caller that handles type errors should not
;; find goals arriving inside that handling.

(defvar termlisp--current-env nil
  "Dynamically bound evaluation context during `tl-run'.")

;;; Thunks ---------------------------------------------------------------

(defun tl-force (value)
  "Force VALUE to weak head normal form; memoize if it is a thunk."
  (cond
   ((not (tl-thunk-p value)) value)
   ((tl-thunk-forced-p value) (tl-thunk-value value))
   ((tl-thunk-busy-p value)
    (signal 'termlisp-eval-error '("<<loop>> detected while forcing a thunk")))
   (t
    (setf (tl-thunk-busy-p value) t)
    (let ((saved termlisp--current-env))
      (unwind-protect
          (let* ((termlisp--current-env
                  (or (tl-thunk-ctx value)
                      (and (tl-thunk-env value)
                           (tl-env-resolve-current (tl-thunk-env value)))
                      termlisp--current-env))
                 (v (tl-run (tl-thunk-expr value) (tl-thunk-env value))))
            (setf (tl-thunk-value value) v)
            (setf (tl-thunk-forced-p value) t)
            v)
        (setq termlisp--current-env saved)
        (setf (tl-thunk-busy-p value) nil))))))

(defun tl-make-arg-thunks (exprs env)
  "Turn argument expressions EXPRS into thunks capturing ENV."
  (mapcar (lambda (e) (tl-make-thunk e env)) exprs))

;;; Lambda application ---------------------------------------------------

(defun tl-bind-param-thunks (params thunks base-env)
  "Extend BASE-ENV binding PARAMS to THUNKS in order."
  (let ((new base-env) (params params) (thunks thunks))
    (while params
      (push (cons (car params) (car thunks)) new)
      (setq params (cdr params) thunks (cdr thunks)))
    new))

(defun tl-bind-params (params args base-env caller-env)
  "Extend BASE-ENV binding PARAMS to thunks of ARGS evaluated in CALLER-ENV."
  (tl-bind-param-thunks params (tl-make-arg-thunks args caller-env) base-env))

(defun tl-compile-lambda-params (params env)
  "Compile PARAMS as term-lisp patterns using the constructors of ENV.
A bare symbol that names a nullary constructor is a constructor pattern,
exactly as it is in a `define' clause.  A dotted tail or a bare symbol
is first read as the canonical `(:rest NAME)' parameter."
  (mapcar (lambda (p)
            (tl-pattern-parse
             p (lambda (s) (gethash s (tl-env-constructors env)))))
          (tl-params-normalize params)))

;;; Clause selection -----------------------------------------------------

(cl-defstruct (tl-clause (:constructor tl-make-clause (name params body)))
  name params body)

(defun tl-match-ctx-for-eval ()
  "Build a match context that forces thunks and evaluates literals/guards."
  (tl-make-match-ctx
   :force #'tl-force
   :lit-eval (lambda (expr) (tl-run expr nil))
   :guard-eval (lambda (expr bindings) (tl-run expr bindings))
   :lambda-value
   (lambda (value)
     (let ((v (tl-force value)))
       (cond
        ((tl-closure-p v) v)
        ((tl-function-p v) v)
        ((and (symbolp v)
              (gethash v (tl-env-functions termlisp--current-env)))
         (tl-make-function (gethash v (tl-env-functions termlisp--current-env))))
        (t v))))))

(defun tl-select-clause (clauses arg-thunks)
  "Return `(clause . bindings)' for the first matching CLAUSES, or nil."
  (let ((ctx (tl-match-ctx-for-eval)) (result nil))
    (while (and clauses (not result))
      (let ((r (tl-match-seq (tl-clause-params (car clauses)) arg-thunks nil ctx)))
        (when r
          (setq result (cons (car clauses) (cdr r)))))
      (setq clauses (cdr clauses)))
    result))

(defun tl-params-rest-p (params)
  "Non-nil when compiled PARAMS has a rest parameter.
Both the macro spelling `rest' and the runtime `list-rest' absorb the
remaining arguments."
  (cl-some (lambda (p) (memq (car-safe p) '(rest list-rest))) params))

(defun tl-clause-arity (clause)
  "Return the number of arguments CLAUSE binds.
That is its parameter count less any `rest' parameter, which
absorbs whatever else the call supplies."
  (cl-count-if-not (lambda (p) (memq (car-safe p) '(rest list-rest)))
                   (tl-clause-params clause)))

(defun tl-clauses-min-arity (clauses)
  "Return the smallest arity among CLAUSES."
  (cl-loop for c in clauses minimize (tl-clause-arity c)))

(defun tl-clauses-max-arity (clauses)
  "Return the largest arity among CLAUSES."
  (cl-loop for c in clauses maximize (tl-clause-arity c)))

(defun tl-apply-clauses (clauses arg-thunks label)
  "Return (BODY ENV SURPLUS) for the first CLAUSES member matching ARG-THUNKS.
Fewer arguments than every clause binds yields the pending
application itself, a `tl-partial' over the clause list; more
arguments than any clause binds runs the clause that takes the
leading ones and leaves the rest in SURPLUS, for the caller to
apply to what the body produces.  LABEL names the callee in the
error when no clause matches."
  (let ((n (length arg-thunks))
        (sel (tl-select-clause clauses arg-thunks)))
    (cond
     (sel (list (tl-clause-body (car sel)) (cdr sel) nil))
     ((< n (tl-clauses-min-arity clauses))
      (tl-make-partial (tl-make-function clauses) arg-thunks))
     ((> n (tl-clauses-max-arity clauses))
      (let ((lead (tl-select-clause
                   clauses
                   (cl-subseq arg-thunks 0 (tl-clauses-max-arity clauses)))))
        (if lead
            (list (tl-clause-body (car lead)) (cdr lead)
                  (nthcdr (tl-clause-arity (car lead)) arg-thunks))
          (signal 'termlisp-eval-error
                  (list (format "No matching clause for %s" label))))))
     (t (signal 'termlisp-eval-error
                (list (format "No matching clause for %s" label)))))))

(defun tl-apply-thunks (fv arg-thunks label)
  "Return (BODY ENV SURPLUS) to continue applying FV to ARG-THUNKS, or signal.
A callee that binds more arguments than arrived yields the
`tl-partial' value itself, which remembers this call and continues
it on the next application; SURPLUS holds the argument thunks FV
did not consume, for the caller to apply to what the body
produces.  LABEL names the callee in the no-clause error."
  (cond
   ((tl-partial-p fv)
    (tl-apply-thunks (tl-partial-fv fv)
                     (append (tl-partial-args fv) arg-thunks)
                     label))
   ((tl-closure-p fv)
    (let* ((params (tl-closure-params fv))
           (arity (cl-count-if-not
                   (lambda (p) (memq (car-safe p) '(rest list-rest)))
                   params))
           (has-rest (tl-params-rest-p params)))
      (if (< (length arg-thunks) arity)
          (tl-make-partial fv arg-thunks)
        (let ((m (tl-match-seq
                  params
                  (if has-rest
                      arg-thunks
                    (cl-subseq arg-thunks 0 arity))
                  nil (tl-match-ctx-for-eval))))
          (unless m
            (signal 'termlisp-eval-error
                    (list (format "No matching clause for lambda %S"
                                  (tl-closure-params fv)))))
          (list (tl-closure-body fv)
                (append (cdr m) (tl-closure-env fv))
                (if has-rest
                    nil
                  (nthcdr arity arg-thunks)))))))
   ((tl-function-p fv)
    (tl-apply-clauses (tl-function-clauses fv) arg-thunks label))
   ((and (symbolp fv)
         (gethash fv (tl-env-functions termlisp--current-env)))
    (tl-apply-thunks
     (tl-make-function (gethash fv (tl-env-functions termlisp--current-env)))
     arg-thunks label))
   (t (signal 'termlisp-eval-error
              (list (format "Not a function: %s"
                            (tl-value->message fv)))))))

(defun tl-apply-step (fv args caller-env label)
  "Return (BODY ENV SURPLUS) to continue applying FV to ARGS, or signal.
CALLER-ENV is where ARGS are evaluated when their parameter is
bound; see `tl-apply-thunks' for the pending application a partial
one yields and the SURPLUS a caller must apply to the body's
result.  LABEL names the callee in errors."
  (tl-apply-thunks fv (tl-make-arg-thunks args caller-env) label))

(defun tl-resolve-callable (fv)
  "Resolve FV to a closure/function object, or return it unchanged."
  (cond
   ((tl-closure-p fv) fv)
   ((tl-function-p fv) fv)
   ((and (symbolp fv) (gethash fv (tl-env-functions termlisp--current-env)))
    (tl-make-function (gethash fv (tl-env-functions termlisp--current-env))))
   (t fv)))

;;; User macros ----------------------------------------------------------
;;
;; A macro is ordinary term-lisp code that runs while a form is being
;; read into a program, not while the program runs.  The code it consumes
;; and produces is the same data the reader returns: symbols, numbers,
;; strings and conses.  That is what makes the system Lux-like without a
;; second syntax tree type -- `Code' is just term-lisp data.
;;
;; Two definition spellings are accepted, both Lux-shaped in intent:
;;
;;   (macro (NAME PATTERN...) BODY)
;;       A pattern-matching macro.  PATTERN is read exactly like a
;;       `define' parameter, except that a bare name binds a piece of
;;       syntax and `'LITERAL' matches that literal code.  Repeated
;;       clauses with the same NAME match in order.
;;
;;   (macro NAME EXPR)
;;       A raw macro function.  EXPR is evaluated now to a function of
;;       one argument, the list of argument forms, and its result is the
;;       expansion.  This is the `Macro = List Code -> List Code' shape
;;       Lux uses when the template syntax is not enough.
;;
;; A body returns either one form or `(splice FORM...)', which at top
;; level expands to several forms.  `quote', `quasiquote', `unquote' and
;; `unquote-splicing' build those forms; `gensym' makes a fresh name for
;; hygiene, and `code-head'/`code-tail'/`code-list' manipulate syntax as
;; a list when pattern matching is not enough.

(cl-defstruct (tl-macro (:constructor tl-make-macro (name)))
  "One user macro.  Exactly one of CLAUSES and FUNCTION is normally set.
CLAUSES is a list of `tl-clause' objects for the pattern spelling;
FUNCTION is the expansion function for the raw spelling."
  name clauses function)

(cl-defstruct (tl-splice (:constructor tl-make-splice (forms)))
  "A macro result that expands to several forms, in FORMS."
  forms)

;; A splice is an expansion result that can still reach a renderer (a
;; macro body may pass one to `print').  Name the shape; walking FORMS
;; would print the macro's output as a host structure.
(add-to-list 'tl-value-printers (cons #'tl-splice-p (lambda (_v) "#<splice>")))
(add-to-list 'tl-identity-value-predicates #'tl-splice-p)

(defvar tl-expand-depth 0
  "Current nesting depth of macro expansion.
A macro that expands to itself would otherwise loop forever; the depth
is bounded by `tl-expand-limit'.")

(defconst tl-expand-limit 40
  "How deeply macro expansion may nest before it is refused.
Each level of expansion costs a few dozen host frames -- the expander
calls the macro, runs its body and quasiquotes the result -- so the
bound is comfortably below `max-lisp-eval-depth': the point is to report
the loop as a macro error, not to hand the host a stack overflow.")

(defun tl--macro-conflict (name what)
  "Signal that macro NAME is being redefined in a conflicting style.
WHAT describes the style the existing definition used, for the message."
  (signal 'termlisp-eval-error
          (list (format "macro %s is already defined as a %s"
                        name what))))

(defun tl-macro-parse-param (param)
  "Read macro parameter PARAM as a pattern over syntax.
A quoted parameter, `'LITERAL', matches exactly that piece of code.  A
bare name binds syntax; a list destructures a form; `(:list NAME)' binds
the remaining arguments."
  (cond
   ((and (consp param) (eq (car param) 'quote) (= (length param) 2))
    (list 'code (cadr param)))
   ((and (consp param) (eq (car param) :code) (= (length param) 2))
    (list 'code (cadr param)))
   (t (tl-pattern-parse param nil))))

(defun tl-register-macro (env form)
  "Register the top-level `macro' FORM in ENV and return its name.
FORM is either `(macro (NAME PATTERN...) BODY)' or `(macro NAME EXPR)'.
The first spelling appends a clause; the second evaluates EXPR now and
installs the resulting function.  A name may not mix the two spellings."
  (let ((target (cadr form)))
    (cond
     ((consp target)
      (let* ((name (car target))
             (params (mapcar #'tl-macro-parse-param (cdr target)))
             (body (caddr form))
             (old (gethash name (tl-env-macros env))))
        (unless (symbolp name)
          (signal 'termlisp-eval-error
                  (list (format "macro name must be a symbol: %S" name))))
        (unless body
          (signal 'termlisp-eval-error
                  (list (format "macro %s requires a body" name))))
        (when (and old (tl-macro-function old))
          (tl--macro-conflict name "raw function"))
        ;; Build a fresh struct rather than appending to the one the
        ;; environment already holds: a load's snapshot shares values,
        ;; so mutating a macro in place would survive the rollback.
        (let ((clauses (and old (tl-macro-clauses old))))
          (unless (cl-some (lambda (clause)
                             (and (equal (tl-clause-params clause) params)
                                  (equal (tl-clause-body clause) body)))
                           clauses)
            (setq clauses (append clauses
                                  (list (tl-make-clause name params body)))))
          (let ((macro (tl-make-macro name)))
            (setf (tl-macro-clauses macro) clauses)
            (puthash name macro (tl-env-macros env))))
        name))
     ((symbolp target)
      (unless (caddr form)
        (signal 'termlisp-eval-error
                (list (format "macro %s requires an expansion expression" target))))
      (let ((old (gethash target (tl-env-macros env)))
            (termlisp--current-env env))
        (when (and old (tl-macro-clauses old))
          (tl--macro-conflict target "pattern clause"))
        (let ((macro (tl-make-macro target)))
          (setf (tl-macro-function macro)
                (tl-run (caddr form) nil))
          (puthash target macro (tl-env-macros env)))
        target))
     (t
      (signal 'termlisp-eval-error
              (list (format "Malformed macro definition: %S" form)))))))

(defun tl-syntax-thunk (form)
  "Return a forced thunk holding FORM, the syntax a macro parameter sees."
  (let ((thunk (tl-make-thunk nil nil)))
    (setf (tl-thunk-value thunk) form)
    (setf (tl-thunk-forced-p thunk) t)
    thunk))

(defun tl-code-normalize (value)
  "Force VALUE deeply enough to be code, leaving atoms and non-conses as they are.
A macro builds its result from lazily evaluated pieces; expansion needs
a concrete form, so constructor fields and other thunks are forced."
  (let ((value (if (tl-thunk-p value) (tl-force value) value)))
    (if (consp value)
        (cons (tl-code-normalize (car value))
              (tl-code-normalize (cdr value)))
      value)))

(defun tl-apply-macro (env form)
  "Expand one macro call FORM in ENV.
Return either a single form or a `tl-splice' of several forms."
  (let* ((name (car form))
         (macro (gethash name (tl-env-macros env))))
    (unless (tl-macro-p macro)
      (signal 'termlisp-eval-error
              (list (format "No macro named %s" name))))
    (let* ((termlisp--current-env env)
           result)
      (cond
       ((tl-macro-clauses macro)
        (let ((step (tl-apply-clauses
                     (tl-macro-clauses macro)
                     (mapcar #'tl-syntax-thunk (cdr form))
                     (symbol-name name))))
          (when (tl-partial-p step)
            (signal 'termlisp-eval-error
                    (list (format "macro %s: too few arguments" name))))
          (when (nth 2 step)
            (signal 'termlisp-eval-error
                    (list (format "macro %s: too many arguments" name))))
          (setq result (tl-run (nth 0 step) (nth 1 step)))))
       ((tl-macro-function macro)
        (let ((step (tl-apply-thunks
                     (tl-macro-function macro)
                     (list (tl-syntax-thunk (cdr form)))
                     (symbol-name name))))
          (when (tl-partial-p step)
            (signal 'termlisp-eval-error
                    (list (format "macro %s: expansion function needs the argument list"
                                  name))))
          (when (nth 2 step)
            (signal 'termlisp-eval-error
                    (list (format "macro %s: expansion function took too many arguments"
                                  name))))
          (setq result (tl-run (nth 0 step) (nth 1 step)))))
       (t
        (signal 'termlisp-eval-error
                (list (format "Macro %s has no expansion" name)))))
      (if (tl-splice-p result)
          (tl-make-splice (mapcar #'tl-code-normalize (tl-splice-forms result)))
        (tl-code-normalize result)))))

(defun tl-expand-do-stmt (env stmt)
  "Expand macros in one `do' statement STMT under ENV."
  (if (and (consp stmt) (eq (cadr stmt) '<-))
      (list (car stmt) '<- (tl-expand-expr env (caddr stmt)))
    (tl-expand-expr env stmt)))

(defun tl-expand-expr (env form)
  "Expand macros in expression FORM under ENV.
Quoted data, quotation forms and declarations are left alone; bindings
are expanded where expressions stand, not where patterns do."
  (cond
   ((atom form) form)
   ((memq (car form) '(quote quasiquote macro macroexpand macroexpand-1))
    form)
   ((and (symbolp (car form))
         (gethash (car form) (tl-env-macros env)))
    (tl-expand--with-depth
     (car form)
     (lambda ()
       (let ((expanded (tl-apply-macro env form)))
         (if (tl-splice-p expanded)
             (let ((forms (tl-splice-forms expanded)))
               (if (= (length forms) 1)
                   (tl-expand-expr env (car forms))
                 (signal 'termlisp-eval-error
                         (list (format "macro %s expanded to %d forms where one is required"
                                       (car form) (length forms))))))
           (tl-expand-expr env expanded))))))
   ((memq (car form) '(datatype datatype-extension class instance : reduce))
    form)
   ((eq (car form) 'define)
    (cons 'define
          (cons (cadr form)
                (mapcar (lambda (body) (tl-expand-expr env body))
                        (cddr form)))))
   ((eq (car form) 'rewrite)
    (cons 'rewrite
          (cons (cadr form)
                (mapcar (lambda (body) (tl-expand-expr env body))
                        (cddr form)))))
   ((eq (car form) 'lambda)
    (cons 'lambda
          (cons (cadr form)
                (mapcar (lambda (body) (tl-expand-expr env body))
                        (cddr form)))))
   ((eq (car form) 'let)
    (cond
     ((tl-monad-let-p form)
      ;; A malformed monadic let has to say so in its own words: mapping
      ;; over what is not a binding list would report a host error
      ;; instead of the language's.
      (tl-monad-let-check-form form)
      (cons 'let
            (cons (cadr form)
                  (cons (mapcar (lambda (binding)
                                  (list (car binding)
                                        (tl-expand-expr env (cadr binding))))
                                (caddr form))
                        (mapcar (lambda (body) (tl-expand-expr env body))
                                (cdddr form))))))
     ((listp (cadr form))
      (cons 'let
            (cons (mapcar (lambda (binding)
                            (list (car binding)
                                  (tl-expand-expr env (cadr binding))))
                          (cadr form))
                  (mapcar (lambda (body) (tl-expand-expr env body))
                          (cddr form)))))
     (t form)))
   ((eq (car form) 'case)
    ;; Patterns are not expressions, so only the scrutinee and the clause
    ;; bodies are walked.  The result uses the uniform spelling even when
    ;; the source wrote `of' or `=>'.
    (let ((parsed (tl-case-clauses form)))
      (cons 'case
            (cons (tl-expand-expr env (car parsed))
                  (mapcar (lambda (clause)
                            (list (car clause)
                                  (tl-expand-expr env (cadr clause))))
                          (cdr parsed))))))
   ((eq (car form) 'do)
    (if (tl-do-has-dict-p form)
        (cons 'do
              (cons (cadr form)
                    (mapcar (lambda (stmt) (tl-expand-do-stmt env stmt))
                            (cddr form))))
      (cons 'do (mapcar (lambda (stmt) (tl-expand-do-stmt env stmt))
                        (cdr form)))))
   (t (cons (tl-expand-expr env (car form))
            (mapcar (lambda (form) (tl-expand-expr env form))
                    (cdr form))))))

(defun tl-expand--with-depth (name thunk)
  "Call THUNK with macro-expansion depth one deeper, naming macro NAME.
Refuse past `tl-expand-limit'.  The binding has to extend over the
caller's expansion of the result, not just the macro call, which is why
the depth lives here and every recursive expansion path goes through it."
  (let ((tl-expand-depth (1+ tl-expand-depth)))
    (when (> tl-expand-depth tl-expand-limit)
      (signal 'termlisp-eval-error
              (list (format "Macro expansion of %s exceeded %d levels"
                            name tl-expand-limit))))
    (funcall thunk)))

(defun tl-expand-top (env form)
  "Return the list of top-level forms FORM expands to under ENV.
A `macro' definition is registered and expands to nothing; a macro call
may expand to one form or to a `splice' of several."
  (cond
   ((and (consp form) (eq (car form) 'macro))
    (tl-register-macro env form)
    nil)
   ((and (consp form)
         (symbolp (car form))
         (gethash (car form) (tl-env-macros env)))
    (tl-expand--with-depth
     (car form)
     (lambda ()
       (let ((expanded (tl-apply-macro env form)))
         (if (tl-splice-p expanded)
             (mapcan (lambda (one) (tl-expand-top env one))
                     (tl-splice-forms expanded))
           (tl-expand-top env expanded))))))
   (t (list (tl-expand-expr env form)))))

(defun tl-expand-forms (env forms)
  "Expand macros in FORMS under ENV, registering definitions in order.
Return the expanded top-level forms, with `macro' definitions consumed."
  (let ((expanded nil))
    (dolist (form forms)
      (dolist (one (tl-expand-top env form))
        (push one expanded)))
    (nreverse expanded)))

(defun tl-macroexpand-1 (env form)
  "Expand FORM once if its head names a macro in ENV; otherwise return FORM.
A splice result comes back as the list of its forms, so a caller can see
that the expansion was multi-form."
  (if (and (consp form)
           (symbolp (car form))
           (gethash (car form) (tl-env-macros env)))
      (let ((expanded (tl-apply-macro env form)))
        (if (tl-splice-p expanded)
            (tl-splice-forms expanded)
          expanded))
    form))

(defun tl-macroexpand (env form)
  "Expand FORM at the top level under ENV until its head is not a macro."
  (let ((current form)
        (steps 0))
    (while (and (consp current)
                (symbolp (car current))
                (gethash (car current) (tl-env-macros env)))
      (setq steps (1+ steps))
      (when (> steps tl-expand-limit)
        (signal 'termlisp-eval-error
                (list (format "Macro expansion of %s exceeded %d levels"
                              (car current) tl-expand-limit))))
      (setq current (tl-macroexpand-1 env current)))
    current))

;;; Quasiquotation -------------------------------------------------------

(defun tl-quasiquote--splice-list (value)
  "Return the elements of VALUE as a proper list, or signal.
`unquote-splicing' needs a list of forms; lazily built constructor
fields are forced so a macro may compute that list with ordinary code."
  (let ((value (tl-force value))
        (items nil))
    (while (consp value)
      (push (tl-force (car value)) items)
      (setq value (tl-force (cdr value))))
    (unless (null value)
      (signal 'termlisp-eval-error
              '("unquote-splicing expects a proper list")))
    (nreverse items)))

(defun tl-quasiquote (datum depth cenv)
  "Expand DATUM at quasiquote DEPTH, evaluating unquotes in CENV.
DEPTH is 1 at the outermost backquote; a nested backquote increments it
and an unquote decrements it, so only an unquote at depth 1 runs."
  (cond
   ((not (consp datum)) datum)
   ((and (eq (car datum) 'unquote) (null (cddr datum)))
    (if (= depth 1)
        (let ((value (tl-run (cadr datum) cenv)))
          (if (tl-thunk-p value) (tl-force value) value))
      (list 'unquote (tl-quasiquote (cadr datum) (1- depth) cenv))))
   ((and (eq (car datum) 'quasiquote) (null (cddr datum)))
    (list 'quasiquote (tl-quasiquote (cadr datum) (1+ depth) cenv)))
   ((and (eq (car datum) 'unquote-splicing) (null (cddr datum)))
    (if (= depth 1)
        (signal 'termlisp-eval-error
                '("unquote-splicing outside a list"))
      (list 'unquote-splicing
            (tl-quasiquote (cadr datum) (1- depth) cenv))))
   (t
    (let ((items datum)
          (out nil))
      (while (consp items)
        (let ((item (car items)))
          (if (and (= depth 1)
                   (consp item)
                   (eq (car item) 'unquote-splicing)
                   (null (cddr item)))
              (dolist (one (tl-quasiquote--splice-list
                            (tl-run (cadr item) cenv)))
                (push one out))
            (push (tl-quasiquote item depth cenv) out)))
        (setq items (cdr items)))
      (if (null items)
          (nreverse out)
        ;; An improper tail is code too: preserve it rather than
        ;; pretending every quasiquoted list is proper.
        (nconc (nreverse out)
               (tl-quasiquote items depth cenv)))))))


;;; do-notation ----------------------------------------------------------

(defun tl-do-has-dict-p (form)
  "Non-nil if FORM is `(do DICT STMT...)' (explicit monad operand).
A dictionary is a symbol naming a `MonadDict' and must be followed by at
least one statement.  Everything else is the first statement of a
type-directed block, so `(do (Just 1))' and `(do Nothing)' are blocks of
one bare action rather than a dictionary with no body."
  (let ((second (cadr form)))
    (and second (symbolp second) (consp (cddr form)))))

(defun tl-do--finish (stmts dict)
  "Return the final computation of STMTS, or signal when there is none.
DICT, when non-nil, selects `monad-return' over the class-method
`return'.  A final `(return e)' keeps its spelling; any other final
statement is itself a computation of the monad and stands as written."
  (when (null stmts)
    (signal 'termlisp-eval-error '("do requires at least one statement")))
  (let ((last (car (last stmts))))
    (when (and (consp last) (eq (cadr last) '<-))
      (signal 'termlisp-eval-error '("do cannot end with a binding")))
    (if (and (consp last) (eq (car last) 'return))
        (if dict
            (list 'monad-return dict (cadr last))
          (list 'return (cadr last)))
      last)))

(defun tl-seq-begin (forms)
  "Fold FORMS into a single expression using the strict `seq' builtin.
The last form's value is returned; earlier forms are forced for their side
effects.  A single form is returned unchanged."
  (if (null (cdr forms))
      (car forms)
    (let ((acc (car (last forms))))
      (dolist (f (reverse (butlast forms)))
        (setq acc (list 'seq f acc)))
      acc)))

(defun tl-let-check-form (form)
  "Signal unless FORM is a well-shaped `(let ((PATTERN EXPR)...) BODY...)'.
The evaluator reaches a `let' through `tl-desugar-let'; inference no
longer does, because it hands the bindings to `tl-infer-ir-Let' instead
of wrapping them in a lambda.  Both ask the same questions of the same
form, so the questions live here once -- otherwise a malformed binding
reaches inference as an elisp `wrong-type-argument' where the evaluator
used to raise a termlisp error."
  (let ((bindings (cadr form)) (body (cddr form)))
    (when (and bindings (not (listp bindings)))
      (signal 'termlisp-eval-error '("let requires a binding list")))
    (dolist (b bindings)
      (unless (and (consp b) (consp (cdr b)) (null (cddr b)))
        (signal 'termlisp-eval-error
                (list (format "Invalid let binding: %S" b)))))
    (unless body
      (signal 'termlisp-eval-error '("let requires a body")))))

(defun tl-desugar-let (form)
  "Desugar FORM `(let ((PATTERN EXPR)...) BODY...)' into an
inline-lambda application.  Each PATTERN is read exactly as a lambda
parameter, so a binding can destructure the value its EXPR produced.
Bindings are parallel: each EXPR is evaluated in the enclosing scope and
the patterns are bound together, matching Scheme's `let'.  The body is
an implicit `begin', returning its last expression.

This is the *evaluator's* lowering.  Inference does not come this way:
it keeps the bindings as bindings so that `tl-infer-ir-Let' can quantify
the ones worth quantifying, where a lambda application admits no
generalization at all."
  (tl-let-check-form form)
  (let ((bindings (cadr form)) (body (cddr form)) (names nil) (exprs nil))
    (dolist (b bindings)
      (push (car b) names)
      (push (cadr b) exprs))
    (cons (list 'lambda (nreverse names) (tl-seq-begin body))
          (nreverse exprs))))

(defun tl-case-clauses (form)
  "Return `(SCRUTINEE . CLAUSES)' for the case FORM.
The surface spelling is

  (case EXPR [of] (PATTERN BODY) ...)

and each clause may also be written `(PATTERN => BODY)', the Idris2
spelling.  The optional `of' is accepted for the same reason: it is the
word that separates the scrutinee from the alternatives in Idris, and
reading it costs nothing.  Every clause is returned in the uniform
two-element shape `(PATTERN BODY)', so the evaluator, the checker and
the elaborator can share one reading of the form."
  (unless (and (consp form) (eq (car form) 'case))
    (signal 'termlisp-eval-error (list (format "Not a case form: %S" form))))
  (let* ((rest (cdr form))
         (scrut (car rest))
         (rest (cdr rest))
         (rest (if (and (consp rest) (eq (car rest) 'of))
                   (cdr rest)
                 rest)))
    (unless scrut
      (signal 'termlisp-eval-error '("case requires a scrutinee")))
    (unless rest
      (signal 'termlisp-eval-error '("case requires at least one clause")))
    (cons scrut
          (mapcar
           (lambda (clause)
             (cond
              ;; (PATTERN BODY)
              ((and (consp clause)
                    (consp (cdr clause))
                    (null (cddr clause)))
               clause)
              ;; (PATTERN => BODY)
              ((and (consp clause)
                    (consp (cdr clause))
                    (consp (cddr clause))
                    (null (cdddr clause))
                    (eq (cadr clause) '=>))
               (list (car clause) (caddr clause)))
              (t
               (signal 'termlisp-eval-error
                       (list (format "Malformed case clause: %S" clause))))))
           rest))))

(defun tl-desugar-list (form)
  "Desugar FORM `(list EXPR...)' into nested `Cons' applications.
`(list)' becomes `Nil'.  Coalton's `make'/`make-list' expand the same way:
a variadic form has no fixed arity to give a Hindley-Milner scheme, so it is
rewritten into constructor applications *before* inference, where `Cons'
already has one.  The result type is a homogeneous `List' of the elements'
type."
  (let ((acc 'Nil))
    (dolist (x (reverse (cdr form)) acc)
      (setq acc (list 'Cons x acc)))))

;;; Scheme-style variadic operators
;;
;; Lisp's arithmetic and boolean operators take any number of operands;
;; the prelude and the primitives only need to spell the two-operand
;; case because a curried language has no variadic arrow to give an
;; n-ary function.  A call with more (or, where Scheme has an identity,
;; fewer) operands is therefore rewritten into the nested two-operand
;; calls inference and evaluation already understand, exactly as `list'
;; is rewritten into `Cons' applications.  A two-operand call is left
;; alone, so the rewrite terminates after one step.

(defconst tl-nary-operators
  '(+ * - / < <= > >= = min max gcd lcm and or append list-append
    string-append)
  "Operators whose calls are variadic in the Scheme sense.
See `tl-nary-expansion'.")

(defconst tl--nary-no-rewrite 'tl--nary-no-rewrite
  "Sentinel returned by `tl-nary-expansion' when a form stands as written.")

(defun tl-nary--fold (op args)
  "Fold ARGS left-associatively with the binary operator OP."
  (let ((acc (car args)))
    (dolist (x (cdr args) acc)
      (setq acc (list op acc x)))))

(defun tl-nary--chain (op link args)
  "Chain (OP A B), (OP B C), ... over ARGS, joining with LINK.
Comparisons link through `and'; the boolean operators link through
themselves so `or' keeps its short-circuit."
  (if (null (cddr args))
      (list op (car args) (cadr args))
    (list link
          (list op (car args) (cadr args))
          (tl-nary--chain op link (cdr args)))))

(defun tl-nary-expansion (form)
  "Return FORM as nested two-operand calls, or `tl--nary-no-rewrite'.
FORM is a call whose head is in `tl-nary-operators'.  A two-operand call
is returned untouched; a longer one is folded (or chained through `and'
for the comparisons), and a shorter one is padded with the operator's
identity where Scheme defines one.  Arity errors are signalled here, so
the checker and the evaluator give the same answer."
  (if (not (and (consp form) (memq (car form) tl-nary-operators)))
      tl--nary-no-rewrite
    (let ((op (car form))
          (args (cdr form))
          (n (length (cdr form))))
      (pcase op
        ('+ (cond ((= n 0) 0)
                  ((= n 1) (car args))
                  ((= n 2) tl--nary-no-rewrite)
                  (t (tl-nary--fold '+ args))))
        ('* (cond ((= n 0) 1)
                  ((= n 1) (car args))
                  ((= n 2) tl--nary-no-rewrite)
                  (t (tl-nary--fold '* args))))
        ('- (cond ((= n 0)
                   (signal 'termlisp-type-error
                           '("- expects at least one argument")))
                  ((<= n 2) tl--nary-no-rewrite)
                  (t (tl-nary--fold '- args))))
        ('/ (cond ((= n 0)
                   (signal 'termlisp-type-error
                           '("/ expects at least one argument")))
                  ((= n 1) (list '/ 1 (car args)))
                  ((= n 2) tl--nary-no-rewrite)
                  (t (tl-nary--fold '/ args))))
        ((or '< '<= '> '>= '=)
         (cond ((< n 2)
                (signal 'termlisp-type-error
                        (list (format "%s expects at least 2 arguments" op))))
               ((= n 2) tl--nary-no-rewrite)
               (t (tl-nary--chain op 'and args))))
        ((or 'min 'max)
         (cond ((= n 0)
                (signal 'termlisp-type-error
                        (list (format "%s expects at least 1 argument" op))))
               ((<= n 2) tl--nary-no-rewrite)
               (t (tl-nary--fold op args))))
        ('gcd (cond ((= n 0) 0)
                    ((= n 1) (car args))
                    ((= n 2) tl--nary-no-rewrite)
                    (t (tl-nary--fold 'gcd args))))
        ('lcm (cond ((= n 0) 1)
                    ((= n 1) (car args))
                    ((= n 2) tl--nary-no-rewrite)
                    (t (tl-nary--fold 'lcm args))))
        ('and (cond ((= n 0) 'True)
                    ((= n 1) (list 'and (car args) 'True))
                    ((= n 2) tl--nary-no-rewrite)
                    (t (tl-nary--chain 'and 'and args))))
        ('or (cond ((= n 0) 'False)
                   ((= n 1) (list 'or (car args) 'False))
                   ((= n 2) tl--nary-no-rewrite)
                   (t (tl-nary--chain 'or 'or args))))
        ((or 'append 'list-append)
         (cond ((= n 0) 'Nil)
               ((= n 1) (car args))
               ((= n 2) tl--nary-no-rewrite)
               (t (tl-nary--fold op args))))
        ('string-append
         (cond ((= n 0) "")
               ((= n 1) (car args))
               ((= n 2) tl--nary-no-rewrite)
               (t (tl-nary--fold 'string-append args))))))))

(defun tl-desugar-do-method (form)
  "Desugar `(do STMT...)' to `bind'/`return' class-method calls.
The monad type is left to inference; the elaborator inserts the resolved
instance dictionary at each method call site.  The block's last statement
is its result -- `(return e)' or any other action -- and earlier
statements are bound and discarded."
  (let* ((stmts (cdr form))
         (init (butlast stmts))
         (acc (tl-do--finish stmts nil)))
    (dolist (stmt (reverse init))
      (if (and (consp stmt) (eq (cadr stmt) '<-))
          (setq acc (list 'bind (caddr stmt) (list 'lambda (list (car stmt)) acc)))
        (setq acc (list 'bind stmt (list 'lambda (list (gensym "ignored")) acc)))))
    acc))

(defun tl-desugar-do (form)
  "Desugar `(do ...)' into nested bind/return calls.
With an explicit dictionary, `(do DICT STMT...)' becomes
monad-bind/monad-return calls; without one, `(do STMT...)' becomes
class-method `bind'/`return' calls for type-directed elaboration.  Each
STMT is `(NAME <- EXPR)' or a bare monadic expression; the last statement
is the block's result and need not be `(return EXPR)'.  The block is
desugared here so it may appear as a top-level or nested `do' form."
  (if (tl-do-has-dict-p form)
      (let* ((dict (cadr form))
             (stmts (cddr form))
             (init (butlast stmts))
             (acc (tl-do--finish stmts dict)))
        (dolist (stmt (reverse init))
          (if (and (consp stmt) (eq (cadr stmt) '<-))
              (setq acc (list 'monad-bind dict (caddr stmt)
                              (list 'lambda (list (car stmt)) acc)))
            (setq acc (list 'monad-bind dict stmt
                            (list 'lambda (list (gensym "ignored")) acc)))))
        acc)
    (tl-desugar-do-method form)))

;;; Monadic let (Lux-style) ---------------------------------------------

;; Lux's monadic `let' puts the monad first and the bindings after it:
;;
;;     (let MONAD ((PATTERN EXPR) ...) BODY)
;;
;; The ordinary `let' puts a binding list where the monad goes, so the
;; shape is unambiguous: a symbol in that position is the monad.  The
;; bindings are sequential -- each EXPR sits inside the continuation of
;; the ones before it and sees their names -- and BODY is itself a
;; computation in MONAD, as in Lux: the innermost continuation returns
;; it unchanged, with no implicit `monad-return'.  `_' discards a
;; binding, a pattern destructures the value the action produced, and
;; several body forms are an implicit `seq' of the last over the
;; earlier ones, matching the ordinary `let'.  A binding is expanded
;; through `monad-fmap' and `monad-conjoint' rather than a primitive
;; bind: `conjoint (fmap (lambda (PATTERN) rest) expr)' is exactly the
;; `each'/`conjoint' decomposition Lux's own macro performs.

(defun tl-monad-let-p (form)
  "Non-nil if FORM spells the monadic `let', `(let MONAD BINDINGS BODY)'."
  (and (consp form)
       (eq (car form) 'let)
       (cadr form)
       (symbolp (cadr form))))

(defun tl-monad-let-check-form (form)
  "Signal unless FORM is a well-shaped monadic let.
A binding's left-hand side is a pattern, just as a `lambda' or `define'
parameter is: `(let MONAD (((Pair a b) ACTION)) BODY)' destructures the
value the action produces.  As with a `do' binding, the pattern matches
the *unwrapped* value -- `(Just x)' is not a useful pattern here because
the continuation receives the `x', not the `Just x'."
  (let ((bindings (caddr form))
        (body (cdddr form)))
    (unless (listp bindings)
      (signal 'termlisp-eval-error
              '("monadic let requires a binding list")))
    (dolist (b bindings)
      (unless (and (consp b)
                   (consp (cdr b)) (null (cddr b)))
        (signal 'termlisp-eval-error
                (list (format "Invalid monadic let binding: %S" b)))))
    (unless body
      (signal 'termlisp-eval-error '("monadic let requires a body")))))

(defun tl-desugar-monad-let (form)
  "Desugar `(let MONAD ((PATTERN EXPR)...) BODY...)' into fmap/conjoint calls.
Each EXPR is evaluated inside the continuations of the bindings before
it, so a later expression can use an earlier name.  BODY is a
computation in MONAD and is returned as written; only the bindings are
rewritten.  A binding becomes `conjoint (fmap (lambda (PATTERN) BODY) EXPR)',
which is the `each'/`conjoint' decomposition Lux's own `let' uses --
join and map rather than a primitive bind.  PATTERN is read exactly as
a `lambda' parameter, and matches the value EXPR produces."
  (tl-monad-let-check-form form)
  (let ((monad (cadr form))
        (bindings (caddr form))
        (acc (tl-seq-begin (cdddr form))))
    (dolist (b (reverse bindings))
      (setq acc (list 'monad-conjoint monad
                      (list 'monad-fmap monad
                            (list 'lambda (list (car b)) acc)
                            (cadr b)))))
    acc))

;;; Monadic verbs that need more than one dictionary instantiation ------
;;
;; `monad-deferred', `monad-and' and `monad-when' each use the monad at
;; two different value types -- the before/after actions, the two halves
;; of a pair, the test and the action.  A dictionary value records its
;; operations at one instantiation, so an ordinary function taking that
;; value as a parameter cannot use it at both.  Written as syntax, each
;; expansion repeats the dictionary symbol at every use, and a
;; generalized dictionary (see `tl-syntactic-value-p') may be
;; instantiated afresh at each occurrence -- the same elaboration
;; strategy Coalton uses for a constrained call site.

(defun tl-monad-verb-check (form arity)
  "Signal unless FORM has ARITY arguments after its head."
  (unless (= (length (cdr form)) arity)
    (signal 'termlisp-eval-error
            (list (format "%s takes %d argument%s"
                          (car form) arity (if (= arity 1) "" "s"))))))

(defun tl-desugar-monad-deferred (form)
  "Expand `(monad-deferred MONAD BEFORE AFTER)' into a monadic `let'.
BEFORE's value is kept and AFTER runs for its effect; the two may have
different value types because each uses the dictionary separately."
  (tl-monad-verb-check form 3)
  (let ((monad (nth 1 form))
        (before (nth 2 form))
        (after (nth 3 form))
        (it (gensym "deferred")))
    (tl-desugar-monad-let
     (list 'let monad
           (list (list it before) (list '_ after))
           (list 'monad-return monad it)))))

(defun tl-desugar-monad-and (form)
  "Expand `(monad-and MONAD THIS THAT)' into a monadic `let'.
The two actions may have different value types; the result pairs them."
  (tl-monad-verb-check form 3)
  (let ((monad (nth 1 form))
        (this (nth 2 form))
        (that (nth 3 form))
        (a (gensym "this"))
        (b (gensym "that")))
    (tl-desugar-monad-let
     (list 'let monad
           (list (list a this) (list b that))
           (list 'monad-return monad (list 'Pair a b))))))

(defun tl-desugar-monad-when (form)
  "Expand `(monad-when MONAD TEST ACTION)' into a monadic `let'.
TEST is bound and ACTION runs only when it is `True'.  The action's
value is discarded and the result is `Unit' in MONAD, so the test and
the action may have different value types."
  (tl-monad-verb-check form 3)
  (let ((monad (nth 1 form))
        (test (nth 2 form))
        (action (nth 3 form))
        (b (gensym "test"))
        (ignored (gensym "ignored")))
    (tl-desugar-monad-let
     (list 'let monad
           (list (list b test))
           (list 'if b
                 (list 'monad-bind monad action
                       (list 'lambda (list ignored)
                             (list 'monad-return monad 'Unit)))
                 (list 'monad-return monad 'Unit))))))

(defun tl-reduce--term (term)
  "Rewrite the `list', `do' and monadic `let' forms in TERM.
All three are forms inference expands before it types them -- `list'
into constructor applications, `do' into its `bind'/`return' calls,
and the monadic `let' into `monad-bind' calls -- and a reduction whose
type side sees one spelling while the graph is built from another would
be answering about two different terms.  An ordinary `let' and `lambda'
are left alone: inference keeps `let' as a binding, and neither it nor
a lambda is an application any rewrite rule of this environment speaks
about, so they stand in the term as written."
  (cl-labels ((walk (x)
                (cond
                 ((atom x) x)
                 ((eq (car x) 'list) (walk (tl-desugar-list x)))
                 ((eq (car x) 'do) (walk (tl-desugar-do x)))
                 ((eq (car x) 'monad-deferred)
                  (walk (tl-desugar-monad-deferred x)))
                 ((eq (car x) 'monad-and)
                  (walk (tl-desugar-monad-and x)))
                 ((eq (car x) 'monad-when)
                  (walk (tl-desugar-monad-when x)))
                 ((tl-monad-let-p x) (walk (tl-desugar-monad-let x)))
                 (t (cons (walk (car x)) (walk (cdr x)))))))
    (walk term)))

(defun tl-reduce-term (term env)
  "Return the normal form of TERM under ENV's rewrite rules, as a term.
TERM is read as a term, not evaluated: it goes into a graph the way it
is written, every function of ENV that the type layer can read unfolds
through `tl-dpo-normalize' -- the same unfolding `tl-nbe-nf' performs,
the same `tl-graph-whnf' hooked to the same `tl-nbe-whnf' -- and the
graph is rendered back.  A name nothing unfolds stays as itself, so an
open term comes back open and a free variable is not mistaken for
anything it might be bound to later.  This is what a rewrite rule is
asked of at the value level: not `is this argument already a value',
which forcing answers, but what the rules do with the term underneath
the values.

The walk is bounded by the environment's `:fuel', and exhaustion
signals `termlisp-eval-error' -- a rewrite that will not stop is what
that error class is for.  The verdict of the DPO gluing condition, if
any cut along the way was not local, is left in `tl-dpo-last-gluing'."
  (let* ((nbe (tl-nbe env nil))
         (rules (tl-nbe--rules nbe))
         (tl-graph-whnf (lambda (arg) (tl-nbe-whnf arg nbe))))
    (tl-node->sexp
     (tl-dpo-normalize (tl-graph-root (tl-graph-build (tl-reduce--term term)))
                       rules
                       (or (tl-env-option env :fuel) 100000)
                       'termlisp-eval-error))))

;;; Driver ---------------------------------------------------------------

;; Known limitations (not addressed here):
;; * Forcing a variable-bound thunk in tail position pushes a `memoize'
;;   frame, so the continuation heap grows O(n) for the `if'-function loop
;;   idiom.  This avoids Elisp stack growth but is not constant-space.
;; * `:fuel' is a per-`tl-run' budget, not a global budget across nested
;;   `tl-run' calls (e.g. thunk forcing or literal/guard evaluation).

(defun tl-run (expr env)
  "Evaluate EXPR in lexical ENV to weak head normal form."
  (let* ((termlisp--current-env (or termlisp--current-env (termlisp-make-env)))
         (control expr) (cenv env) (kont nil) (value nil) (mode 'eval)
         (done nil)
         (fuel (or (tl-env-option termlisp--current-env :fuel) 100000)))
    (while (not done)
      (when (<= fuel 0)
        (signal 'termlisp-eval-error '("fuel exhausted")))
      (setq fuel (1- fuel))
      (if (eq mode 'eval)
          (cond
           ((symbolp control)
            (let* ((cell (tl-lookup control cenv))
                   (v (cond (cell (cdr cell))
                            ((not (tl-function-p control))
                             (let ((bf (tl-resolve-value control)))
                               (if bf bf control)))
                            (t control))))
              (cond
               ((and (tl-thunk-p v) (not (tl-thunk-forced-p v)))
                (let ((tk v))
                  (when (tl-thunk-busy-p tk)
                    (signal 'termlisp-eval-error '("<<loop>> detected")))
                  (setf (tl-thunk-busy-p tk) t)
                  (push (list 'memoize tk) kont)
                  (setq cenv (tl-thunk-env tk) control (tl-thunk-expr tk))))
               ((tl-thunk-p v)
                (setq value (tl-thunk-value v) mode 'ret))
               (t (setq value v mode 'ret)))))
           ((atom control) (setq value control mode 'ret))
           ((consp control)
            (let ((head (car control)) (args (cdr control)))
              (cond
               ;; A rational or complex literal is a tower cons, which
               ;; would otherwise look like an application of `frac' or
               ;; `cplx'.  The reader produces exactly these shapes and
               ;; no source can name the constructors, so they are
               ;; self-evaluating; a quoted one is already the value.
               ((and (fboundp 'tl-number-literal-p)
                     (tl-number-literal-p control))
                (setq value control mode 'ret))
               ((and (consp head) (eq (car head) 'lambda))
                (let ((step (tl-apply-step
                             (tl-make-closure
                              (tl-compile-lambda-params
                               (cadr head) termlisp--current-env)
                              (caddr head) cenv)
                             args cenv "lambda")))
                  (if (tl-partial-p step)
                      (setq value step mode 'ret)
                    (when (caddr step)
                      (push (list 'apply (caddr step)) kont))
                    (setq control (car step) cenv (cadr step)))))
               ((eq head 'lambda)
                (setq value (tl-make-closure
                             (tl-compile-lambda-params
                              (cadr control) termlisp--current-env)
                             (caddr control) cenv)
                      mode 'ret))
               ((eq head 'quote)
                (unless (and (consp args) (null (cdr args)))
                  (signal 'termlisp-eval-error
                          '("quote takes exactly one argument")))
                ;; Quoted data is already the code representation: the
                ;; reader returned conses and atoms, and a macro
                ;; consumes exactly that.  No evaluation happens here.
                (setq value (car args) mode 'ret))
               ((eq head 'quasiquote)
                (unless (and (consp args) (null (cdr args)))
                  (signal 'termlisp-eval-error
                          '("quasiquote takes exactly one argument")))
                (setq value (tl-quasiquote (car args) 1 cenv) mode 'ret))
               ((eq head 'macroexpand-1)
                (unless (and (consp args) (null (cdr args)))
                  (signal 'termlisp-eval-error
                          '("macroexpand-1 takes exactly one argument")))
                (setq value (tl-macroexpand-1 termlisp--current-env (car args))
                      mode 'ret))
               ((eq head 'macroexpand)
                (unless (and (consp args) (null (cdr args)))
                  (signal 'termlisp-eval-error
                          '("macroexpand takes exactly one argument")))
                (setq value (tl-macroexpand termlisp--current-env (car args))
                      mode 'ret))
               ((eq head 'do)
                (setq control (tl-desugar-do control)))
               ((eq head 'monad-deferred)
                (setq control (tl-desugar-monad-deferred control)))
               ((eq head 'monad-and)
                (setq control (tl-desugar-monad-and control)))
               ((eq head 'monad-when)
                (setq control (tl-desugar-monad-when control)))
               ((eq head 'let)
                (setq control (if (tl-monad-let-p control)
                                  (tl-desugar-monad-let control)
                                (tl-desugar-let control))))
               ((eq head 'case)
                (let* ((parsed (tl-case-clauses control))
                       (scrutinee (car parsed))
                       (clauses
                        (mapcar
                         (lambda (clause)
                           (tl-make-clause
                            'case
                            (tl-compile-lambda-params
                             (list (car clause)) termlisp--current-env)
                            (cadr clause)))
                         (cdr parsed)))
                       (step (tl-apply-clauses
                              clauses
                              (list (tl-make-thunk scrutinee cenv))
                              "case")))
                  ;; A case body sees the clause's bindings and the
                  ;; enclosing function's locals; the latter is what
                  ;; distinguishes it from a top-level function body,
                  ;; whose environment is only its parameters.
                  (setq control (car step)
                        cenv (append (cadr step) cenv))))
               ((eq head 'list)
                (setq control (tl-desugar-list control)))
               ((eq head 'reduce)
                (unless (and (consp args) (null (cdr args)))
                  (signal 'termlisp-eval-error
                          '("reduce takes exactly one term")))
                (setq value (tl-reduce-term (car args) termlisp--current-env)
                      mode 'ret))
               ;; A locally bound name shadows the operator: only a call
               ;; that would reach the prelude/builtin is expanded.
               ((and (symbolp head)
                     (not (assq head cenv))
                     (not (eq (tl-nary-expansion control)
                              tl--nary-no-rewrite)))
                (setq control (tl-nary-expansion control)))
               ((symbolp head)
                (let ((cell (assq head cenv))
                      (global (assq head (tl-env-globals termlisp--current-env)))
                      (fns (gethash head (tl-env-functions termlisp--current-env))))
                  (cond
                   ((or cell global)
                    (let* ((v (cdr (or cell global)))
                           (fv (tl-resolve-callable (if (tl-thunk-p v) (tl-force v) v))))
                      (if (tl-builtin-fn-p fv)
                          ;; First-class builtin bound as a value (e.g. `foldl + 0 xs').
                          ;; Force each arg via the `builtin' continuation frame, then call.
                          (let ((fn (gethash (tl-builtin-fn-name fv) tl-builtins))
                                (arg-thunks (tl-make-arg-thunks args cenv)))
                            (if (null arg-thunks)
                                (setq value (tl-call-builtin fn nil) mode 'ret)
                              (push (list 'builtin fn nil (cdr arg-thunks)) kont)
                              (let ((tk (car arg-thunks)))
                                (setq cenv (tl-thunk-env tk)
                                      control (tl-thunk-expr tk)))))
                        (let ((step (tl-apply-step fv args cenv "value")))
                          (if (tl-partial-p step)
                              (setq value step mode 'ret)
                            (when (caddr step)
                              (push (list 'apply (caddr step)) kont))
                            (setq control (car step) cenv (cadr step)))))))
                   (fns
                    (let ((step (tl-apply-clauses fns
                                                  (tl-make-arg-thunks args cenv)
                                                  (format "%S" head))))
                      (if (tl-partial-p step)
                          (setq value step mode 'ret)
                        (when (caddr step)
                          (push (list 'apply (caddr step)) kont))
                        (setq cenv (cadr step) control (car step)))))
                   ((tl-builtin-p head)
                    (let ((fn (gethash head tl-builtins))
                          (arg-thunks (tl-make-arg-thunks args cenv)))
                      (if (null arg-thunks)
                          (setq value (tl-call-builtin fn nil) mode 'ret)
                        (push (list 'builtin fn nil (cdr arg-thunks)) kont)
                        (let ((tk (car arg-thunks)))
                          (setq cenv (tl-thunk-env tk)
                                control (tl-thunk-expr tk))))))
                   (t
                    (setq value (if args
                                    (cons head (tl-make-arg-thunks args cenv))
                                  head)
                          mode 'ret)))))
               (t
                (let ((fv (tl-run head cenv)))
                  (if (tl-builtin-fn-p fv)
                      ;; First-class builtin (e.g. `foldl + 0 xs'): force each
                      ;; argument via the `builtin' continuation frame, then call.
                      (let ((fn (gethash (tl-builtin-fn-name fv) tl-builtins))
                            (arg-thunks (tl-make-arg-thunks args cenv)))
                        (if (null arg-thunks)
                            (setq value (tl-call-builtin fn nil) mode 'ret)
                          (push (list 'builtin fn nil (cdr arg-thunks)) kont)
                          (let ((tk (car arg-thunks)))
                            (setq cenv (tl-thunk-env tk)
                                  control (tl-thunk-expr tk)))))
                    (let ((step (tl-apply-step fv args cenv "value")))
                      (if (tl-partial-p step)
                          (setq value step mode 'ret)
                        (when (caddr step)
                          (push (list 'apply (caddr step)) kont))
                        (setq control (car step) cenv (cadr step)))))))))))
        ;; return mode
        (if (null kont)
            (setq done t)
          (let ((frame (pop kont)))
            (pcase (car frame)
              ('memoize
               (let ((tk (cadr frame)))
                 (setf (tl-thunk-value tk) value)
                 (setf (tl-thunk-forced-p tk) t)
                 (setf (tl-thunk-busy-p tk) nil)))
              ('builtin
               (let* ((fn (nth 1 frame))
                      (collected (cons value (nth 2 frame)))
                      (remaining (nth 3 frame)))
                 (if (null remaining)
                     (setq value (tl-call-builtin fn (nreverse collected))
                           mode 'ret)
                   (push (list 'builtin fn collected (cdr remaining)) kont)
                   (let ((tk (car remaining)))
                     (setq cenv (tl-thunk-env tk)
                           control (tl-thunk-expr tk)
                           mode 'eval)))))
              ('apply
               ;; A surplus of arguments: apply what the body produced to
               ;; the thunks the callee did not consume.
               (let* ((extra (nth 1 frame))
                      (fv (tl-resolve-callable
                           (if (tl-thunk-p value) (tl-force value) value))))
                 (if (tl-builtin-fn-p fv)
                     (let ((fn (gethash (tl-builtin-fn-name fv) tl-builtins)))
                       (push (list 'builtin fn nil (cdr extra)) kont)
                       (let ((tk (car extra)))
                         (setq cenv (tl-thunk-env tk)
                               control (tl-thunk-expr tk)
                               mode 'eval)))
                   (let ((step (tl-apply-thunks fv extra "surplus")))
                     (if (tl-partial-p step)
                         (setq value step mode 'ret)
                       (when (caddr step)
                         (push (list 'apply (caddr step)) kont))
                       (setq control (car step) cenv (cadr step) mode 'eval))))))
              (_ (signal 'termlisp-eval-error
                         (list (format "Unknown continuation frame: %S" frame)))))))))
    value))

;;; Formatting -----------------------------------------------------------

(defun termlisp-value->string (v)
  "Render runtime value V as a string, forcing thunks."
  (let ((out nil) (stack (list v)))
    (while stack
      (let ((x (pop stack)))
        (cond
         ((stringp x) (push x out))
         (t
          (setq x (if (tl-thunk-p x) (tl-force x) x))
          (let ((foreign (tl-foreign-repr x)))
            (cond
             ;; A foreign representation renders in its own notation
             ;; (see `tl-value-printers'), before the structural walk.
             (foreign (push foreign out))
             ((consp x)
              (push "(" out)
              (push ")" stack)
              (let* ((vec (vconcat x)) (n (length vec)))
                (dotimes (k n)
                  (let ((idx (- n 1 k)))
                    (push (aref vec idx) stack)
                    (when (> idx 0) (push " " stack))))))
             (t (push (format "%s" x) out))))))))
    (apply #'concat (nreverse out))))

;;; Top-level forms ------------------------------------------------------

(defun tl-eval-define (env form)
  "Handle a top-level `define' FORM in ENV."
  (let ((target (cadr form)))
    (if (consp target)
        (let* ((name (car target))
               (params (tl-compile-lambda-params (cdr target) env))
               (clause (tl-make-clause name params (caddr form))))
          (puthash name
                   (append (gethash name (tl-env-functions env)) (list clause))
                   (tl-env-functions env))
          name)
      (let ((value (tl-run (caddr form) nil)))
        (setf (tl-env-globals env)
              (cons (cons target value) (tl-env-globals env)))
        value))))

(defconst tl-rewrite--trial-fuel 100
  "How many steps a rewrite's locality trial may take.
The subject is the rule's own pattern, which one step already
rewrites; the rest of the budget is there for a reduct that keeps
rewriting itself, and a rule that needs more than this at its own
redex would not settle inside a type either.")

(defun tl-rewrite--locality (rule lhs)
  "Return why RULE's cut at its own pattern LHS is not local, or nil.
LHS is the pattern as written -- for a clause the type layer can
read, it is a term as well -- and it is built into a graph of its own
and reduced with this one rule.  `tl-dpo-normalize' checks every cut
as it happens and leaves the first verdict that is not local in
`tl-dpo-last-gluing'; this function reads the slot back, and leaves
the verdict there for the same callers `tl-reduce-term' documents --
the slot says what the most recent DPO normalisation found, and the
trial is one.  A redex at the root has no holder outside the match,
so the first cut is always local; what the rest of the walk can find
is the rule rewriting its own reduct again under a holder it does not
own -- dangling, the only verdict there is.  A pattern that spells
one subterm at two positions does not earn one: SPO folds the shared
node, and a fold wholly inside the redex cannot be observed from
outside; only a fold whose node is held outside leaks, and that is
the dangling case already asked.  A dangling verdict is recorded and
the value reduction goes on -- a value can be re-generalized after a
cut that reaches outside the redex -- and a kind cannot, which is why
the record becomes a refusal here.  A walk that runs out of fuel is
the rule not settling at its own redex.  Return a string naming what
was found, or nil when every cut was local."
  (let ((settled nil)
        (reason nil))
    (condition-case e
        (progn
          (tl-dpo-normalize (tl-graph-root (tl-graph-build lhs))
                            (list rule)
                            tl-rewrite--trial-fuel
                            'termlisp-type-error)
          (setq settled t))
      (termlisp-type-error
       (setq reason (format "the pattern does not settle: %s" (cadr e)))))
    (cond (tl-dpo-last-gluing
           (format "the cut is not local: %s" (car tl-dpo-last-gluing)))
          ((not settled) reason)
          (t nil))))

(defun tl-rewrite-desugar (env form)
  "Return FORM as the `define' form it means, having checked the rewrite.
FORM that is not a `rewrite' comes back untouched, so every dispatcher
may apply this to the forms it handles.

A `rewrite' is `define' with its obligation paid up front.  The form
spells itself `(rewrite (NAME PATTERN...) BODY)': it extends the clause
list of an existing NAME, and the clause goes through only when the
rule it adds preserves the types of the terms it would rewrite.
`tl-preserve-check' decides that against ENV, and `preserved' is the
only verdict that lets the clause in -- `violated' names what broke,
`cannot-check' what ENV could not see, so an environment without
`:type-check' refuses as surely as one that watched the rule fail.

Two further obligations follow from the clause being readable by the
type layer at all: a clause the type layer can choose may be unfolded
inside a type, so `tl-kind-preserve-check' must find the rule
preserving the kinds of both its sides as well, and the rule is tried
at its own pattern through `tl-dpo-normalize' so that
`tl-rewrite--locality' can ask whether every cut it takes is local.
A value can be re-generalized after a cut that reaches outside the
redex, which is why `tl-reduce-term' only records that verdict; a
kind cannot, so here it refuses.

Every refusal is a `termlisp-type-error'
raised before any dispatcher has appended anything, so a refused rewrite
leaves the environment exactly as it was.

What gets through is handed to `define''s own handler as the equivalent
`define' form, so the clause reaches the type side and the evaluation
side exactly as a `define' would -- coverage announcements,
forward-name registration and signature checking included."
  (if (not (and (consp form) (eq (car form) 'rewrite)))
      form
    (let* ((target (cadr form))
           (name (and (consp target) (car target)))
           (body (caddr form)))
      (unless (and (consp target) (symbolp (car target)))
        (signal 'termlisp-type-error
                '("rewrite extends a function: (rewrite (NAME pattern...) body)")))
      (when (gethash name (tl-env-method-env env))
        (signal 'termlisp-type-error
                (list (format "rewrite of %s: a class method's clauses come from its instances"
                              name))))
      (unless (or (gethash name (tl-env-functions env))
                  (gethash name (tl-env-clauses env)))
        (signal 'termlisp-type-error
                (list (format "rewrite of %s: no such function to extend" name))))
      (let* ((params (tl-compile-lambda-params (cdr target) env))
             ;; The rule a single clause is: NAME applied to the pattern,
             ;; rewriting to the body.  `tl-nbe--make-rule' returns nil
             ;; for a clause the type layer could never choose -- guard,
             ;; or, and, dot, rest -- and such a clause has no
             ;; preservation question to ask, which is the same as no
             ;; answer.
             (rule (tl-nbe--make-rule
                    name (list (tl-make-clause name params body)))))
        (unless rule
          (signal 'termlisp-type-error
                  (list (format "rewrite of %s: the pattern is not one the type layer can read"
                                name))))
        (let ((verdict (tl-preserve-check env rule)))
          (unless (eq (car verdict) 'preserved)
            (signal 'termlisp-type-error
                    (list (format "rewrite of %s refused: %s"
                                  name (cdr verdict))))))
        (let ((kverdict (tl-kind-preserve-check env rule)))
          (unless (eq (car kverdict) 'preserved)
            (signal 'termlisp-type-error
                    (list (format "rewrite of %s refused: %s"
                                  name (cdr kverdict))))))
        (let ((escape (tl-rewrite--locality rule target)))
          (when escape
            (signal 'termlisp-type-error
                    (list (format "rewrite of %s refused: %s"
                                  name escape)))))
        (cons 'define (cdr form))))))

(defun tl-eval-datatype (env form)
  "Handle `(datatype [open] HEAD (CON ARGTYPE...) ...)' in ENV.
HEAD is either the datatype's name or `(NAME PARAM...)', which declares
the type parameters explicitly instead of inferring them from the
constructors.  A constructor may end in `: RESULT' to declare its own
result type, see `tl-split-ctor'; that is what makes an indexed (GADT)
datatype possible.
Datatype declarations are type-checked even when `:type-check' is nil:
constructor argument types are parsed and their schemes registered."
  (let* ((rest (cdr form))
         (open (eq (car rest) 'open))
         (rest (if open (cdr rest) rest))
         (head (car rest))
         ;; `(datatype (Vec a n) ...)' declares its parameter list
         ;; explicitly, which fixes both their order and their scope;
         ;; `(datatype Vec ...)' still infers them from the constructors.
         ;; Only the spelling differs, and declaring them lets an index
         ;; variable be mentioned before any constructor that uses it.
         (declared-p (consp head))
         (name (if declared-p (car head) head))
         ;; A declared parameter may carry its kind: `(a : *)' or
         ;; `(x : (univ a))'.  The names still go where they always
         ;; went, and the annotations ride along beside them, because
         ;; only a kind can say that one parameter's values come out of
         ;; another's -- which is the whole content of `Eq a x y'.  A
         ;; bare symbol keeps meaning what it always meant: a parameter
         ;; whose kind nothing has pinned, left for each use to decide.
         (declared (and declared-p (cdr head)))
         (pnames (and declared
                      (mapcar (lambda (p) (if (consp p) (car p) p)) declared)))
         (pkind-sexps
          (and declared
               (let ((acc nil))
                 (dolist (p declared)
                   (cond
                    ((and (consp p) (eq (cadr p) ':) (= (length p) 3))
                     (push (cons (car p) (caddr p)) acc))
                    ((consp p)
                     (signal 'termlisp-error
                             (list (format "Malformed parameter %S in datatype %S; write it as (NAME : KIND)"
                                           p name))))))
                 (nreverse acc))))
         (ctors (cdr rest))
         (old (gethash name (tl-env-datatypes env))))
    (when old
      (dolist (c (plist-get old :constructors))
        (remhash c (tl-env-constructors env))
        (remhash c (tl-env-type-env env))))
    ;; `cl-defun' distinguishes an omitted optional argument from one
    ;; supplied as nil, and only the latter means "these are declared
    ;; parameters", so the argument must genuinely be left off for the
    ;; inferred spelling.
    (let ((syms (if declared-p
                    (tl-register-datatype-types env name ctors pnames pkind-sexps)
                  (tl-register-datatype-types env name ctors))))
      (puthash name (list :open open :constructors (mapcar #'car ctors) :params syms)
               (tl-env-datatypes env)))
    (dolist (ctor ctors)
      (puthash (car ctor) name (tl-env-constructors env)))
    name))

(defun tl-eval-datatype-extension (env form)
  "Handle `(datatype-extension NAME (CON ARGTYPE...) ...)' in ENV."
  (let* ((name (cadr form))
         (ctors (cddr form))
         (existing (gethash name (tl-env-datatypes env))))
    (unless (and existing (plist-get existing :open))
      (signal 'termlisp-eval-error
              (list (format "Cannot extend non-open datatype %S" name))))
    (tl-register-datatype-types env name ctors (plist-get existing :params))
    (puthash name
             (plist-put existing :constructors
                        (append (plist-get existing :constructors)
                                (mapcar #'car ctors)))
             (tl-env-datatypes env))
    (dolist (ctor ctors)
      (puthash (car ctor) name (tl-env-constructors env)))
    name))

(defun tl-eval-top (env form)
  "Evaluate one top-level FORM in ENV."
  (cond
   ((and (consp form) (eq (car form) 'rewrite))
    (tl-eval-define env (tl-rewrite-desugar env form)))
   ((and (consp form) (eq (car form) 'define)) (tl-eval-define env form))
   ((and (consp form) (eq (car form) 'datatype)) (tl-eval-datatype env form))
   ((and (consp form) (eq (car form) 'datatype-extension))
    (tl-eval-datatype-extension env form))
   ((and (consp form) (eq (car form) ':)) nil)
   ;; A `macro' form is consumed by expansion before evaluation.  If one
   ;; reaches here anyway -- a caller bypassed the expander -- the only
   ;; honest answer is that it declares syntax and produces no value.
   ((and (consp form) (eq (car form) 'macro)) nil)
   (t (tl-run form nil))))

(defun termlisp--eval-form-1 (form env)
  "Evaluate one already-expanded top-level FORM in ENV.
Honors the `:type-check' and `:elaborate' options of ENV.  `do' blocks
are desugared by the checker and elaborator at every depth, and by the
evaluator when no checker runs; the special case for a top-level `do'
is therefore not needed."
  (let* ((termlisp--current-env env)
         ;; Type-level reduction runs against this env, so that a
         ;; signature's `plus n m' can unfold while its type is being
         ;; compared with another.  Left unbound, unification is purely
         ;; structural -- which is exactly what ordinary Hindley-Milner
         ;; checking, with nothing to unfold, wants.
         (tl-nbe-reduce-env env)
         (tl-infer-holes nil))
    (if (tl-env-option env :elaborate)
        (setq form (tl-elaborate-form env form))
      (when (and (tl-env-option env :type-check)
                 (not (and (consp form)
                           (memq (car form) '(datatype datatype-extension)))))
        (tl-typecheck-form env form)))
    ;; A form left with holes is not something to run: the program
    ;; declined to say what belongs in those positions, so there is no
    ;; value to produce.  Evaluating it anyway would only answer `got _'
    ;; about a variable that was never meant to have one.  Report the
    ;; goals instead -- which is what the REPL is for -- and let a
    ;; batch caller see the same thing as a condition.
    (when tl-infer-holes
      (signal 'termlisp-hole (list (tl-goal-lines tl-infer-holes))))
    (tl-eval-top env form)))

(defun termlisp-eval-form (form &optional env)
  "Evaluate a single already-read term-lisp FORM in ENV.
Macros are expanded first, so a form may be a macro call or a `macro'
definition; expansion of a call can produce several top-level forms, all
of which run.  A `macro' definition installs syntax and returns nil."
  (let* ((env (or env (termlisp-make-env)))
         (forms (tl-expand-forms env (list form)))
         (result nil))
    (dolist (one forms result)
      (setq result (termlisp--eval-form-1 one env)))))

(defun termlisp--eval-forms (forms env)
  "Evaluate FORMS in ENV as one batch and return the last value.
A name declared by a later form in FORMS is knowable while an earlier
one is checked, and forward references are linked once the whole batch
has run.  Macros are expanded first, in order, so a later form may use a
macro an earlier one defined and a macro may produce definitions that
belong to the batch."
  (let* ((env (or env (termlisp-make-env)))
         (forms (tl-expand-forms env forms))
         ;; One input is one unit: a name declared by a later form is
         ;; knowable here even though it is not yet in ENV.
         (tl-infer-forward-names (termlisp-collect-forward-names forms))
         (tl-infer-forward-vars (or tl-infer-forward-vars
                                    (make-hash-table :test #'eq)))
         (tl-infer-forward-order nil)
         (tl-infer-forward-regen (or tl-infer-forward-regen
                                     (make-hash-table :test #'eq)))
         (result nil))
    (prog1 (dolist (form forms result)
             (setq result (termlisp--eval-form-1 form env)))
      ;; The whole batch is one unit, so every definition it declares
      ;; is now in ENV and the references made to a forward name before
      ;; its definition arrived can be told what it really was.
      (tl-forward--link))))

(defun termlisp-eval (string &optional env)
  "Parse and evaluate STRING in ENV (creating a fresh env if nil).

`do' blocks at any depth are desugared before elaboration, so a
type-directed `(do ...)' exposes its `bind'/`return' class-method calls
to the elaborator wherever it appears.  A type-directed block still needs
`:elaborate' (rather than `:type-check' alone) to run, because that is
what inserts its dictionaries; an explicit `(do DICT ...)' does not."
  (termlisp--eval-forms (termlisp-parse string) env))

(defun termlisp-eval-submission (string &optional env)
  "Evaluate STRING in ENV as one submission and return its printed value.
ENV defaults to a fresh environment.  This is the driver every
front-end shares: STRING is parsed as one unit (so a name a later form
declares is knowable while an earlier one is checked), every form runs
through `termlisp-eval-form', forward references are linked, the
post-batch coverage check runs once the submission succeeded -- the
first moment every clause of a function typed across it is present --
and a queue left behind by a submission that failed partway is dropped
rather than reported at the next one.  Return nil when STRING holds no
top-level forms.  A form the checker leaves with holes signals
`termlisp-hole' with its goals from inside the batch."
  (let ((forms (termlisp-parse string)))
    (unwind-protect
        (when forms
          (prog1 (termlisp-value->string
                  (termlisp--eval-forms forms env))
            (tl-run-post-batch)))
      ;; A submission that failed partway left a function holding only
      ;; some of its clauses.  Reporting it now would name a clause the
      ;; user has not typed yet, so the queue is dropped instead -- the
      ;; same half-written state `tl-run-post-batch' refuses to report.
      (setq tl-coverage-announcements nil))))

;;; load and remove ------------------------------------------------------
;; A termlisp program reaches its libraries through the `load' builtin:
;; it reads a `.tls' file and evaluates the file's forms into the
;; environment the call is running in, so the definitions the file makes
;; are visible to whatever runs next -- a later form of the same
;; submission, the rest of the calling function, or the REPL.  Two
;; properties of the evaluator make that work without new plumbing: a
;; call head resolves through `tl-env-functions'/`tl-env-globals' of
;; `termlisp--current-env' at the moment the call is applied, and
;; `tl-run' keeps that variable dynamically bound for as long as it
;; runs, thunk forcing included.  The primitives therefore live here and
;; not in `termlisp-builtins', which sits below the reader: loading
;; needs `termlisp-parse-file' and the batch machinery above it.
;;
;; Every load is a transaction over the environment's tables.  A load
;; that finishes journals a `tl-load-record' -- the file and the
;; snapshot `termlisp--env-snapshot' took before it ran -- so `remove'
;; can put the environment back; a load that fails partway restores
;; that snapshot itself and installs nothing, which is the same
;; machinery one step earlier.  The journal is a tree rather than a
;; list: a file loaded while another load is running is recorded under
;; that load, because its definitions go back with the outer load's
;; snapshot and a record left lying around would restore a state no
;; load owns any more.  `remove' takes the most recently completed
;; matching top-level load, so loading twice and removing once
;; returns to the first load's state, and a file loaded inside
;; another load comes out with that load rather than on its own.
;;
;; The file is read with the termlisp reader and its macros are expanded
;; before evaluation, so a `.tls' file is one artifact whether a program
;; loads it through the builtin or a host calls `termlisp-load': neither
;; route involves the Emacs Lisp reader or a host macro.
;;
;; A library also has a name.  `provide' stamps a feature onto the
;; record of the load it runs inside, and `require' reads those stamps:
;; the journal is elisp's `features' kept per environment, as part of
;; the load machinery instead of beside it, so requiring a name runs
;; the same transaction `load' runs and `remove' undoes the one with
;; the other.  A record joins the journal when its load finishes, but
;; a feature is stamped and read while loads are still running --
;; elisp's `features' is readable the moment `provide' runs -- which
;; is why `termlisp--open-loads' holds the records whose transaction
;; has not closed and the feature lookups walk it together with the
;; journal.  `remove' alone stays with the journal: an open record has
;; no snapshot yet, so there is no earlier moment for it to restore.

(defcustom termlisp-load-path nil
  "Directories `require' searches for the file that provides a feature.
Each entry is a directory holding `<NAME>.tls' files; nil means only
the host's `default-directory' is searched.  Like elisp's
`load-path', entries are not walked recursively -- a library in a
subdirectory is named with slashes in its feature.  The suffix is
appended blindly, as elisp appends `.el'."
  :type '(repeat directory)
  :group 'termlisp)

(defvar termlisp--open-loads nil
  "Load records whose transaction is still open, outermost first.
`termlisp--load-invoke' binds it around a load's forms, so its last
element is the record whose forms are running now -- what `provide'
stamps.  A record joins `tl-env-loads' or its parent's children only
when its load finishes, but `provide' and `require' work while a load
is still running: elisp's `features' is readable the moment `provide'
runs, so those lookups walk the journal together with this chain.
Nil at top level.")

(cl-defstruct (tl-load-record (:constructor tl-make-load-record (file)))
  "One completed load: FILE, the snapshot to restore, nested loads, features.
SNAPSHOT is what `termlisp--env-snapshot' took before FILE's forms
ran, and restoring it is the whole of `remove'.  CHILDREN are the
loads FILE itself performed, most recent first; they live here and
not in `tl-env-loads' because they only exist as part of FILE's
load -- removing FILE removes them with it, which is what stops a
stale child record from restoring a state the parent already undid.
`remove' refuses a nested record by name; the tree exists for the
parent's sake.  FILE is the expanded file name, recorded the way
`remove' expands its own argument.  FEATURES is the list of names
the load stamped with `provide', most recent first; `require'
answers from them and the REPL banner prefers them to FILE."
  file snapshot children (features nil))

(defconst termlisp--snapshot-tables
  '((tl-env-functions . identity)
    (tl-env-datatypes . copy-sequence)
    (tl-env-constructors . identity)
    (tl-env-type-env . identity)
    (tl-env-sig-env . identity)
    (tl-env-kind-env . identity)
    (tl-env-class-env . identity)
    (tl-env-instance-env . identity)
    (tl-env-method-env . identity)
    (tl-env-clauses . identity)
    (tl-env-macros . identity))
  "The env tables a load can write, paired with the copier for their values.
`copy-sequence' earns its place in one row: `tl-eval-datatype-extension'
extends a datatype with `plist-put', which overwrites the value cell
of the stored plist in place, so a snapshot sharing that plist would
grow its constructors back on restore.  Every other table is written
only by replacing its value with a fresh one -- clause lists and
instance lists by `append', schemes and classes by `puthash' -- so
sharing those values is sound.")

(defun termlisp--env-snapshot (env)
  "Copy every part of ENV a load can change, for `termlisp--env-restore'.
The result is (TABLES . GLOBALS), where TABLES is an alist of
\(ACCESSOR . COPY) and GLOBALS a fresh copy of `tl-env-globals'.
`options' and `current' are not copied: no load form can reach
either, and `current' has no writer at all."
  (cons (mapcar (lambda (cell)
                  (let ((copy (make-hash-table :test #'eq)))
                    (maphash (lambda (k v)
                               (puthash k (funcall (cdr cell) v) copy))
                             (funcall (car cell) env))
                    (cons (car cell) copy)))
                termlisp--snapshot-tables)
        (copy-sequence (tl-env-globals env))))

(defun termlisp--env-restore (env snapshot)
  "Restore the tables of ENV from SNAPSHOT.
The live hash tables are cleared and refilled in place rather than
replaced, so anything already holding one keeps seeing the truth."
  (dolist (cell (car snapshot))
    (let ((live (funcall (car cell) env))
          (copy (cdr cell)))
      (clrhash live)
      (maphash (lambda (k v) (puthash k v live)) copy)))
  (setf (tl-env-globals env) (copy-sequence (cdr snapshot))))

(defun termlisp--load-invoke (env file run-forms)
  "Run FILE's load into ENV by evaluating RUN-FORMS, transactionally.
The environment is snapshotted before RUN-FORMS runs.  A run that
finishes journals its record -- at the head of `tl-env-loads' for a
top-level load, under the record of the load FILE ran inside
otherwise -- and a run that signals restores the snapshot and journals
nothing, so a failed load leaves the environment exactly as it was.
RUN-FORMS is called for effect; whatever it returns is ignored, and
it is responsible for its own forward-name machinery and for
flushing coverage (`tl-run-post-batch') if the load's file is to be
checked.  While it runs the new record is the last element of
`termlisp--open-loads', which is what `provide' stamps.  FILE is
expanded against `default-directory' and recorded expanded, which is
also the rule `remove' expands its argument by."
  (let ((snapshot (termlisp--env-snapshot env))
        (record (tl-make-load-record (expand-file-name file)))
        (outer-opens termlisp--open-loads)
        (outer-queue tl-coverage-announcements)
        (loaded nil))
    (unwind-protect
        (let ((tl-coverage-announcements nil)
              (termlisp--open-loads (append outer-opens (list record))))
          (funcall run-forms)
          (setf (tl-load-record-snapshot record) snapshot)
          (if outer-opens
              (push record
                    (tl-load-record-children (car (last outer-opens))))
            (push record (tl-env-loads env)))
          (setq loaded t))
      (setq tl-coverage-announcements outer-queue)
      (unless loaded (termlisp--env-restore env snapshot)))))

(defun termlisp--load-match-p (record file)
  "Say whether RECORD is the load of FILE, an already-expanded name.
Recorded names are compared as strings first; a file reached through
a different spelling -- a symlink, another relative path -- still
matches when both files exist and `file-equal-p' says they are the
same one.  `file-equal-p' needs both files present and signals about
one that is gone, which is why the existence guards come first:
removing a library whose file has since been deleted must work."
  (or (string-equal (tl-load-record-file record) file)
      (and (file-exists-p (tl-load-record-file record))
           (file-exists-p file)
           (file-equal-p (tl-load-record-file record) file))))

(defun termlisp--find-record (records match top)
  "Find the most recent record among RECORDS or below one MATCH likes.
MATCH is called with each record and the search descends under every
record it answers non-nil for.  TOP is the top-level record the
search has descended under so far, nil while it is still at the top.
Return the record and its top-level ancestor as \(RECORD . TOP), or
nil.  A record is examined before its children because a nested load
finishes before the load that started it, so parent-after-children is
completion order and the first match is the most recent one."
  (catch 'termlisp--found
    (dolist (record records)
      (when (funcall match record)
        (throw 'termlisp--found (cons record top)))
      (let ((found (termlisp--find-record
                    (tl-load-record-children record)
                    match
                    (or top record))))
        (when found (throw 'termlisp--found found))))
    nil))

(defun termlisp--find-load (records file top)
  "Find the most recent load of FILE among RECORDS or below one of them.
FILE is an already-expanded name and `termlisp--load-match-p' decides
which record is its load.  TOP and the answer are as in
`termlisp--find-record': the top-level ancestor comes with the
record, or nil when FILE is not loaded anywhere below."
  (termlisp--find-record
   records (lambda (record) (termlisp--load-match-p record file)) top))

(defun termlisp--feature-member-p (record name)
  "Say whether RECORD carries the feature NAME.
`string-equal' decides, so what a program required and what its
library provided need only be equal."
  (and (cl-find name (tl-load-record-features record) :test #'string-equal)
       t))

(defun termlisp--find-feature (records name top)
  "Find the most recent record providing the feature NAME below RECORDS.
TOP and the answer are as in `termlisp--find-load': the top-level
ancestor comes with the record, or nil when no record carries NAME."
  (termlisp--find-record
   records (lambda (record) (termlisp--feature-member-p record name)) top))

(defun termlisp--record-universe (env)
  "Return every load record of ENV that `provide' and `require' see.
A record joins `tl-env-loads' when its load finishes, but a feature
is stamped and read while loads are still running, so the records of
loads still open -- the `termlisp--open-loads' chain, with the
children of each -- are part of the answer.  `remove' never comes
here: an open record has no snapshot yet, so there is no earlier
moment for it to restore."
  (append (tl-env-loads env) termlisp--open-loads))

(defun termlisp--provide (name env)
  "Stamp the feature NAME onto the load that is running, answering `Unit'.
That load is the last element of `termlisp--open-loads', the record
`termlisp--load-invoke' made for the file whose forms are running
into ENV; stamping it is all `provide' does -- the journal of ENV
takes the record when the load finishes.  A file may stamp the same
name twice: the second time answers without doing it again, as in
elisp.  A feature some other record already carries is an error
naming both that file and this one, because two libraries claiming
one name is what a namespace exists to prevent.  NAME outside any
load is an error: a feature with no record behind it would be one
`remove' could never take away."
  (let ((record (car (last termlisp--open-loads))))
    (unless record
      (signal 'termlisp-eval-error
              (list (format "provide: %s: no load in progress" name))))
    (if (termlisp--feature-member-p record name)
        'Unit
      (let ((other (termlisp--find-feature
                    (termlisp--record-universe env) name nil)))
        (when other
          (signal 'termlisp-eval-error
                  (list (format "provide: %s is already provided by %s"
                                name
                                (tl-load-record-file (car other))))))
        (push name (tl-load-record-features record))
        'Unit))))

(defun termlisp--remove-load (file env)
  "Undo the most recent top-level load of FILE into ENV, answering `Unit'.
The snapshot taken before that load ran goes back over ENV's tables,
so every name the load declared becomes unknown again, every name it
extended returns to the clauses it had before, and the type layer's
tables return with the rest -- a later submission checks against the
same environment the value tables show.  The record is dropped with
the records of every load FILE itself performed: their definitions
went back with the snapshot, and a record left behind would restore
that state a second time from a load that no longer exists.
A file loaded as part of another load is refused rather than undone
on its own: its snapshot is a moment inside the enclosing
transaction, and restoring that moment would take the enclosing
load's later work with it, which is not what naming this file means.
What a remove cannot reach is a value already in hand -- a function
value carries its clauses, not its name -- so what a name resolves to
afterwards is decided here and not retroactively.
FILE expands against `default-directory' exactly as it did for
`load'.  FILE may also be a feature name some load provided, found
after the path search fails, so a library goes by whichever of its
two names its user knows -- and a name that is neither a loaded file
nor a live feature is an error rather than a silently accepted
no-op."
  (let* ((want (expand-file-name file))
         (found (or (termlisp--find-load (tl-env-loads env) want nil)
                    (termlisp--find-feature (tl-env-loads env) file nil))))
    (unless found
      (signal 'termlisp-eval-error
              (list (format "remove: %s is not loaded" file))))
    (when (cdr found)
      (signal 'termlisp-eval-error
              (list (format "remove: %s was loaded inside %s; remove that file to undo them both"
                            file
                            (tl-load-record-file (cdr found))))))
    (let ((record (car found)))
      (setf (tl-env-loads env)
            (delq record (tl-env-loads env)))
      (termlisp--env-restore env (tl-load-record-snapshot record)))
    'Unit))

(defun termlisp--read-tls-forms (file)
  "Read FILE's top-level forms, naming FILE in a parse error."
  (condition-case e
      (termlisp-parse-file file)
    (termlisp-parse-error
     (signal 'termlisp-parse-error
             (list (format "%s: %s" file (cadr e)))))))

(defun termlisp--load-forms (file env forms &optional feature check-coverage)
  "Load FORMS, read from FILE, into ENV as one transaction.
FILE is only the name recorded in the journal and used in messages.
Macros are expanded first, in order, so the file may define and use its
own syntax; the expanded forms then receive the same forward-name
machinery and coverage treatment a submission does.  CHECK-COVERAGE, nil
only for the bundled prelude, decides whether the file's coverage queue
is flushed at the end.  FEATURE, when non-nil, must be provided by the
time the load would journal, which is what `require' verifies.  The
transaction itself is `termlisp--load-invoke': success journals FILE for
`remove', failure restores the environment and installs nothing."
  (termlisp--load-invoke
   env file
   (lambda ()
     (let* ((forms (tl-expand-forms env forms))
            (tl-infer-forward-names (termlisp-collect-forward-names forms))
            (tl-infer-forward-vars (or tl-infer-forward-vars
                                       (make-hash-table :test #'eq)))
            (tl-infer-forward-order nil)
            (tl-infer-forward-regen (or tl-infer-forward-regen
                                        (make-hash-table :test #'eq))))
       (dolist (form forms)
         (termlisp--eval-form-1 form env))
       ;; The file is one batch, so this is the first moment every
       ;; definition in it has all of its clauses.
       (tl-forward--link)
       (when check-coverage
         (tl-run-post-batch))
       (when feature
         (unless (termlisp--find-feature
                  (list (car (last termlisp--open-loads))) feature nil)
           (signal 'termlisp-eval-error
                   (list (format "require: %s loaded without providing %s"
                                 file feature))))))))
  'Unit)

(defun termlisp--load-file (file env &optional feature check-coverage)
  "Load the `.tls' FILE into ENV, answering `Unit'.
A missing or unreadable file is refused before any form is evaluated.
The file is read with `termlisp-parse-file' and only read: nothing
writes it back.  FEATURE and CHECK-COVERAGE are passed to
`termlisp--load-forms'."
  (unless (file-readable-p file)
    (signal 'termlisp-eval-error
            (list (format "load: cannot read %s" file))))
  (termlisp--load-forms file env (termlisp--read-tls-forms file)
                        feature check-coverage))

(defun termlisp--load-tls-file (file env &optional feature)
  "Load the `.tls' FILE into ENV as one batch, answering `Unit'.
FILE's forms run through `termlisp-eval-form', so ENV's `:type-check'
and `:elaborate' options decide how each is checked and every name the
file declares lands in ENV's own tables -- which is where the evaluator
looks names up, so a later form sees them whether it belongs to the
loading submission or arrives afterwards.  The file is one batch: its
declarations are knowable forward inside it, by the same forward-name
machinery a submission gets, and its coverage is flushed once, so
loading in the middle of a submission cannot report that submission's
half-written functions -- the enclosing batch's queue is set aside and
restored by `termlisp--load-invoke', which also makes the load a
transaction: success journals FILE for `remove', failure restores the
environment and installs nothing.  When FEATURE is non-nil the load
must leave that feature provided -- by FILE itself or by a file FILE
pulled in -- and the check runs before the record is journalled, so a
file that never provides it fails the transaction like any other
failure; `require' is the caller that passes FEATURE.  A parse error
is re-signalled naming FILE, an unreadable file is refused before any
form is evaluated, and the file itself is only read, never rewritten --
the `.tls' magic string is an editor convention the reader skips as a
comment."
  (termlisp--load-file file env feature t))

(defvar termlisp--requiring nil
  "Features `require' is loading right now, most recent first.
A file that requires the feature it is itself being loaded to
provide would otherwise load itself forever; elisp's `load' refuses
the same recursion by name, and this list is how `require' knows it.
Nil outside a require.")

(defun termlisp--require-library (name env)
  "Load into ENV whatever provides the feature NAME, answering `Unit'.
If a record of ENV -- or one whose load is still open -- already
carries NAME the answer is immediate and nothing loads: requiring is
idempotent per environment, and a file another load pulled in
satisfies a require made anywhere, because its definitions went into
this same environment.  Otherwise NAME with `.tls' appended is
searched for in `termlisp-load-path', `default-directory' alone when
that is nil, and the first readable candidate is loaded through
`termlisp--load-tls-file' with NAME to verify: the feature must be
provided by the time the load would journal, so a file that loads
without providing it is refused with the environment restored.  A
name no file provides is an error listing the directories searched,
and requiring a name whose file is already being loaded to provide
it is refused rather than loaded a second time -- though once such a
file has stamped the feature, its own require is the satisfied kind."
  (if (termlisp--find-feature (termlisp--record-universe env) name nil)
      'Unit
    (when (member name termlisp--requiring)
      (signal 'termlisp-eval-error
              (list (format "require: recursive load of %s" name))))
    (let* ((file (concat name ".tls"))
           (dirs (or termlisp-load-path (list default-directory)))
           (hit (catch 'termlisp--found
                  (dolist (dir dirs)
                    (let ((candidate (expand-file-name file dir)))
                      (when (file-readable-p candidate)
                        (throw 'termlisp--found candidate))))
                  nil)))
      (unless hit
        (signal 'termlisp-eval-error
                (list (format "require: nothing provides %s (searched: %s)"
                              name
                              (mapconcat
                               (lambda (dir)
                                 (directory-file-name (expand-file-name dir)))
                               dirs ", ")))))
      (let ((termlisp--requiring (cons name termlisp--requiring)))
        (termlisp--load-tls-file hit env name))
      'Unit)))

(tl-register-builtin 'load
  (lambda (args)
    (unless (= (length args) 1)
      (signal 'termlisp-type-error
              (list (format "load expects 1 argument, got %d"
                            (length args)))))
    (let ((file (car args)))
      (unless (stringp file)
        (signal 'termlisp-type-error
                (list (format "load expects a String, got %S" file))))
      ;; A relative name expands against the host's `default-directory',
      ;; the same rule `load' itself follows for its own files.
      (termlisp--load-tls-file (expand-file-name file)
                               termlisp--current-env))))

(tl-register-builtin 'remove
  (lambda (args)
    (unless (= (length args) 1)
      (signal 'termlisp-type-error
              (list (format "remove expects 1 argument, got %d"
                            (length args)))))
    (let ((file (car args)))
      (unless (stringp file)
        (signal 'termlisp-type-error
                (list (format "remove expects a String, got %S" file))))
      (termlisp--remove-load file termlisp--current-env))))

(tl-register-builtin 'provide
  (lambda (args)
    (unless (= (length args) 1)
      (signal 'termlisp-type-error
              (list (format "provide expects 1 argument, got %d"
                            (length args)))))
    (let ((name (car args)))
      (unless (stringp name)
        (signal 'termlisp-type-error
                (list (format "provide expects a String, got %S" name))))
      (termlisp--provide name termlisp--current-env))))

(tl-register-builtin 'require
  (lambda (args)
    (unless (= (length args) 1)
      (signal 'termlisp-type-error
              (list (format "require expects 1 argument, got %d"
                            (length args)))))
    (let ((name (car args)))
      (unless (stringp name)
        (signal 'termlisp-type-error
                (list (format "require expects a String, got %S" name))))
      (termlisp--require-library name termlisp--current-env))))

;;; Code-manipulation builtins -------------------------------------------
;;
;; Macros run term-lisp code over term-lisp data, so the operations they
;; need on syntax are ordinary value operations.  The code list is a
;; proper Lisp list -- not the `List' constructor -- because that is what
;; the reader returns and what a macro hands back to the expander.

(defvar tl-gensym-counter 0
  "Counter behind `gensym'.
A gensym is uninterned, so two expansions can never collide through the
reader's symbol table.")

(defun tl--code-one (args name)
  "Signal unless ARGS holds exactly one value; return it.
NAME is the builtin's name, used in the message."
  (unless (= (length args) 1)
    (signal 'termlisp-type-error
            (list (format "%s expects 1 argument, got %d"
                          name (length args)))))
  (car args))

(defun tl--code-list (value name)
  "Signal unless VALUE is a proper list; return it.
NAME is the builtin's name, used in the message."
  (let ((rest value))
    (while (consp rest)
      (setq rest (cdr rest)))
    (unless (null rest)
      (signal 'termlisp-type-error
              (list (format "%s expects a proper list, got %S" name value))))
    value))

(tl-register-builtin 'splice
  (lambda (args)
    (tl-make-splice args)))

(tl-register-builtin 'code-list
  (lambda (args) (copy-sequence args)))

(tl-register-builtin 'code-null?
  (lambda (args) (tl-bool (null (tl--code-one args 'code-null?)))))

(tl-register-builtin 'code-head
  (lambda (args)
    (let ((value (tl--code-one args 'code-head)))
      (if (consp value)
          (car value)
        (signal 'termlisp-type-error
                (list (format "code-head expects a non-empty list, got %S"
                              value)))))))

(tl-register-builtin 'code-tail
  (lambda (args)
    (let ((value (tl--code-one args 'code-tail)))
      (if (consp value)
          (cdr value)
        (signal 'termlisp-type-error
                (list (format "code-tail expects a non-empty list, got %S"
                              value)))))))

(tl-register-builtin 'code-cons
  (lambda (args)
    (unless (= (length args) 2)
      (signal 'termlisp-type-error
              (list (format "code-cons expects 2 arguments, got %d"
                            (length args)))))
    (cons (nth 0 args) (nth 1 args))))

(tl-register-builtin 'code-length
  (lambda (args)
    (length (tl--code-list (tl--code-one args 'code-length) 'code-length))))

(tl-register-builtin 'code-append
  (lambda (args)
    (apply #'append
           (mapcar (lambda (value)
                     (tl--code-list value 'code-append))
                   args))))

(tl-register-builtin 'code-reverse
  (lambda (args)
    (reverse (tl--code-list (tl--code-one args 'code-reverse)
                            'code-reverse))))

(tl-register-builtin 'symbol?
  (lambda (args) (tl-bool (symbolp (tl--code-one args 'symbol?)))))

(tl-register-builtin 'string?
  (lambda (args) (tl-bool (stringp (tl--code-one args 'string?)))))

(tl-register-builtin 'number?
  ;; `number?' is both a code predicate (a reader literal) and the R6RS
  ;; predicate over the whole tower; the tower values cannot appear as
  ;; code before a macro runs, so the wider test is safe here too.
  (lambda (args)
    (let ((x (tl--code-one args 'number?)))
      (tl-bool (if (fboundp 'tl-num-number-p)
                   (tl-num-number-p x)
                 (numberp x))))))

(tl-register-builtin 'symbol->string
  (lambda (args)
    (let ((value (tl--code-one args 'symbol->string)))
      (unless (symbolp value)
        (signal 'termlisp-type-error
                (list (format "symbol->string expects a symbol, got %S"
                              value))))
      (symbol-name value))))

(tl-register-builtin 'string->symbol
  (lambda (args)
    (let ((value (tl--code-one args 'string->symbol)))
      (unless (stringp value)
        (signal 'termlisp-type-error
                (list (format "string->symbol expects a String, got %S"
                              value))))
      (intern value))))

(tl-register-builtin 'gensym
  (lambda (args)
    (when (> (length args) 1)
      (signal 'termlisp-type-error
              (list (format "gensym expects 0 or 1 argument, got %d"
                            (length args)))))
    (let ((prefix (if args (format "%s" (car args)) "g")))
      (setq tl-gensym-counter (1+ tl-gensym-counter))
      (make-symbol (format "%s%d" prefix tl-gensym-counter)))))

(provide 'termlisp-eval)
;;; termlisp-eval.el ends here
