;;; termlisp-emit.el --- Emit Emacs Lisp from termlisp forms -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; Compiles termlisp surface forms to Emacs Lisp.  The emitted code is
;; standalone: functions become `defun's, values `defconst's, `if'
;; becomes the Emacs special form (both branches lazy, matching Aldor's
;; conditional), `and'/`or'/`not' the corresponding special forms, and
;; constructor applications become tagged lists.  Booleans map to t/nil.
;;
;; Supported: single-clause function defines with plain parameters,
;; value defines, lambdas, if, and/and/or/not, arithmetic and
;; comparison operators, constructor applications, nullary constructor
;; references, the list operations first/rest/empty? (inlined to
;; car/cdr-style accesses on tagged lists), even?/odd?, and
;; records/unions, which become plain vectors: (Record v...) and
;; (Union tag payload) emit `vector', (Field v i) emits `aref',
;; (FieldSet v i x) copies and updates, and (UnionCase u i) compares
;; the tag slot.  Statement forms from the loop lowering: Seq emits
;; `progn', Let emits `let*' (sequential bindings), While emits
;; `while', Setq emits `setq', Catch emits `catch', and Break and
;; Iterate throw to the fixed tags tl-loop-break and tl-loop-next.
;; Arrays are vectors: NewArray emits `make-vector', ArrayRef `aref',
;; and ArraySet `aset'.  Top-level statements are emitted as program
;; forms executed in source order.  Nil and Cons are known
;; constructors even without a datatype declaration.  Self tail calls
;; are optimized: a `defun' whose body calls itself in tail position
;; is rewritten as a loop that rebinds its parameters from an argument
;; vector, so tail recursion runs in constant stack.  Multi-clause
;; pattern dispatch is not yet emitted.

;;; Code:

(require 'cl-lib)
(require 'termlisp-base)
(require 'termlisp-pattern)

(define-error 'termlisp-emit-error "Emit error" 'termlisp-error)

(defconst tl-emit--default-ctors
  '((Nil . 0) (Cons . 2))
  "Constructors assumed present in every program, with their arities.")

(cl-defstruct (tl-emit-ctx (:constructor tl-emit-ctx--make)
                           (:copier nil))
  "Emission context: names known to the program being emitted.
The `locals' slot lists the parameters and lambda bindings in scope."
  (functions (make-hash-table :test #'eq))
  (constructors (make-hash-table :test #'eq))
  (locals nil))

(defun tl-emit--ctx-extend (ctx names)
  "Return a context like CTX with NAMES bound as locals."
  (let ((new (tl-emit-ctx--make)))
    (setf (tl-emit-ctx-functions new) (tl-emit-ctx-functions ctx)
          (tl-emit-ctx-constructors new) (tl-emit-ctx-constructors ctx)
          (tl-emit-ctx-locals new)
          (append names (tl-emit-ctx-locals ctx)))
    new))

(defun tl-emit--var-name (sym)
  "Rename a variable symbol that collides with an Emacs Lisp constant.
Aldor allows identifiers such as `t', which Emacs Lisp will not let
`setq' rebind; such a variable is emitted under a prefixed name."
  (if (eq sym 't)
      'tl-var-t
    sym))

(defun tl-emit--ctor-arity (head ctx)
  "Return the arity of constructor HEAD in CTX, or nil."
  (or (gethash head (tl-emit-ctx-constructors ctx))
      (alist-get head tl-emit--default-ctors)))

(defvar tl-emit--positions nil
  "Optional table from a top-level name to an Aldor (FILE LINE COL).
`tl-aldor-source' binds it so an emitter error quotes the source
position of the definition being emitted.")

(defun tl-emit--position (name)
  "Return the source position recorded for NAME, or nil."
  (when tl-emit--positions
    (if (hash-table-p tl-emit--positions)
        (gethash name tl-emit--positions)
      (cdr (assoc name tl-emit--positions)))))

(defun tl-emit--locate (message name)
  "Prefix MESSAGE with NAME's source position when one is recorded."
  (let ((pos (tl-emit--position name)))
    (if pos
        (format "%s:%s:%s: %s" (nth 0 pos) (nth 1 pos) (nth 2 pos) message)
      message)))

(defun tl-emit-program (forms &optional positions)
  "Emit termlisp top-level FORMS as a list of Emacs Lisp forms.
POSITIONS optionally maps a top-level name to a source position that
emitter errors quote."
  (setq forms (mapcar #'tl-emit--prune-form forms))
  (let ((ctx (tl-emit-ctx--make))
        (tl-emit--positions positions)
        (seen (make-hash-table :test #'eq))
        out)
    (tl-emit--collect forms ctx)
    (dolist (form forms (nreverse out))
      (cond ((eq (car-safe form) ':) nil)
            ((eq (car-safe form) 'datatype) nil)
            ((eq (car-safe form) 'define)
             (let ((name (tl-emit--define-name (nth 1 form))))
               (unless (gethash name seen)
                 (puthash name t seen)
                 (let ((emitted
                        (condition-case err
                            (tl-emit--define name
                                             (tl-emit--clauses name forms)
                                             ctx)
                          (termlisp-emit-error
                           (signal 'termlisp-emit-error
                                   (list (tl-emit--locate
                                          (if (stringp (cadr err))
                                              (cadr err)
                                            (format "%S" (cdr err)))
                                          name)))))))
                   (when emitted
                     (push emitted out))))))
            (t
             ;; Top-level statement: emit its expression as a program
             ;; form, executed in source order.
             (push (tl-emit--expr form ctx) out))))))

(defun tl-emit--collect (forms ctx)
  (dolist (form forms)
    (pcase (car-safe form)
      ('define
       (let ((target (nth 1 form)))
         (if (consp target)
             (puthash (car target) t (tl-emit-ctx-functions ctx))
           (when (tl-emit--lambda-p (nth 2 form))
             (puthash target t (tl-emit-ctx-functions ctx))))))
      ('datatype
       ;; The arity is the number of *fields*: a constructor that declares
       ;; its own result type after `:' does not count that as an argument.
       (dolist (ctor (cddr form))
         (puthash (car ctor) (length (car (tl-split-ctor ctor)))
                  (tl-emit-ctx-constructors ctx))))
      (_ nil))))

(defun tl-emit--clauses (name forms)
  (cl-remove-if-not
   (lambda (form)
     (and (eq (car-safe form) 'define)
          (let ((target (nth 1 form)))
            (eq (if (consp target) (car target) target) name))))
   forms))

(defun tl-emit--define-name (target)
  (if (consp target) (car target) target))

(defun tl-emit--lambda-p (form)
  (and (consp form) (eq (car form) 'lambda)))

;;; Liveness and constant folding
;;
;; The loop lowering introduces real variables for every local it may
;; mutate, and a `Let' layer for the entry values.  Some of those
;; bindings are then shadowed by a later binding of the same name, or
;; never read at all; the byte compiler reports them as unused.  The
;; pass below removes a binding when its name is not free in the rest
;; of the `Let' and its initializer has no effect, and removes a
;; `Setq' whose target is not read again in the same body (unless that
;; body is a loop body, where the next iteration or the loop condition
;; may read it).  It also folds `if' with a constant test.

(defun tl-emit--pattern-names (pat)
  "Return the variables bound by pattern PAT."
  (cond
   ((null pat) nil)
   ((symbolp pat) (list pat))
   ((consp pat)
    (if (memq (car pat) '(:literal :code :dot))
        nil
      (mapcan #'tl-emit--pattern-names (cdr pat))))
   (t nil)))

(defun tl-emit--free-vars (expr)
  "Return the variables EXPR reads, as a list."
  (cond
   ((symbolp expr) (list expr))
   ((atom expr) nil)
   ((eq (car expr) 'quote) nil)
   ((eq (car expr) 'lambda)
    (let ((bound (mapcan #'tl-emit--pattern-names (nth 1 expr))))
      (delete-dups
       (delq nil
             (mapcar (lambda (v) (unless (memq v bound) v))
                     (mapcan #'tl-emit--free-vars (cddr expr)))))))
   ((eq (car expr) 'Let)
    (let ((acc nil) (bound nil))
      (dolist (b (nth 1 expr))
        (setq acc (append (cl-set-difference
                           (tl-emit--free-vars (nth 1 b))
                           bound)
                          acc)
              bound (cons (car b) bound)))
      (delete-dups
       (append acc
               (cl-set-difference
                (mapcan #'tl-emit--free-vars (cddr expr))
                bound)))))
   ((eq (car expr) 'Setq)
    (tl-emit--free-vars (nth 2 expr)))
   ((eq (car expr) 'Catch)
    (tl-emit--free-vars (nth 2 expr)))
   ((eq (car expr) 'Throw)
    (tl-emit--free-vars (nth 2 expr)))
   ((eq (car expr) 'UnwindProtect)
    (append (tl-emit--free-vars (nth 1 expr))
            (tl-emit--free-vars (nth 2 expr))))
   ((eq (car expr) 'Delay)
    (tl-emit--free-vars (nth 1 expr)))
   ((eq (car expr) 'Force)
    (tl-emit--free-vars (nth 1 expr)))
   ((memq (car expr) '(Break Iterate)) nil)
   (t
    ;; Include a symbol head: a `Let'-bound function value is called
    ;; through it, and over-approximating only keeps a binding alive.
    (delete-dups
     (append (if (symbolp (car expr)) (list (car expr)) nil)
             (mapcan #'tl-emit--free-vars (cdr expr)))))))

(defun tl-emit--pure-p (expr)
  "Return non-nil when evaluating EXPR has no effect."
  (cond
   ((atom expr) t)
   ((eq (car expr) 'quote) t)
   ((eq (car expr) 'if)
    (and (tl-emit--pure-p (nth 1 expr))
         (tl-emit--pure-p (nth 2 expr))
         (tl-emit--pure-p (nth 3 expr))))
   ((eq (car expr) 'Delay) t)
   ((memq (car expr)
          '(+ - * / < <= > >= eq neq not and or
            zerop even? odd? quo mod truncate expt
            first rest empty? ListFirst ListRest ListEmpty
            zero? Field UnionCase ArrayRef Record Union Cons))
    (cl-every #'tl-emit--pure-p (cdr expr)))
   (t nil)))

(defun tl-emit--prune-body (forms loop-p)
  "Prune the statement list FORMS.
When LOOP-P is nil, drop a `Setq' whose target is not read later."
  (let ((live nil) (out nil))
    (dolist (form (reverse (mapcar (lambda (f)
                                     (tl-emit--prune-form f loop-p))
                                   forms)))
      (if (and (null loop-p)
               (consp form) (eq (car form) 'Setq)
               (symbolp (nth 1 form))
               (not (memq (nth 1 form) live))
               (tl-emit--pure-p (nth 2 form)))
          nil
        (push form out)
        (setq live (delete-dups
                    (append (tl-emit--free-vars form) live)))))
    out))

(defun tl-emit--prune-let (form loop-p)
  "Remove dead bindings from the Let FORM.
LOOP-P says whether the form sits in a loop body."
  (let* ((binds (mapcar (lambda (b)
                          (list (car b) (tl-emit--prune-form (nth 1 b) loop-p)))
                        (nth 1 form)))
         (body (tl-emit--prune-body (cddr form) loop-p))
         (live (delete-dups (mapcan #'tl-emit--free-vars body)))
         (kept nil))
    (dolist (b (reverse binds))
      (if (and (not (memq (car b) live))
               (tl-emit--pure-p (nth 1 b)))
          nil
        (push b kept)
        (setq live (delete-dups
                    (append (tl-emit--free-vars (nth 1 b))
                            (delq (car b) live))))))
    (cond ((null kept)
           (if (null (cdr body)) (car body) (cons 'progn body)))
          (t `(Let ,kept ,@body)))))

(defun tl-emit--prune-form (form &optional loop-p)
  "Return FORM with dead bindings and constant branches removed.
LOOP-P says whether the form sits in a loop body."
  (if (atom form)
      form
    (pcase (car form)
      ('quote form)
      ('define
       (let ((target (nth 1 form)))
         `(define ,target ,(tl-emit--prune-form (nth 2 form) nil))))
      ('Let (tl-emit--prune-let form loop-p))
      ('Seq
       (let ((body (tl-emit--prune-body (cdr form) loop-p)))
         (cond ((null body) nil)
               ((null (cdr body)) (car body))
               (t (cons 'Seq body)))))
      ('While
       `(While ,(tl-emit--prune-form (nth 1 form) loop-p)
          ,@(tl-emit--prune-body (cddr form) t)))
      ('lambda
       `(lambda ,(nth 1 form)
          ,@(mapcar (lambda (e) (tl-emit--prune-form e 'lambda))
                    (cddr form))))
      ('Catch
       `(Catch ,(nth 1 form) ,(tl-emit--prune-form (nth 2 form) 'lambda)))
      ('UnwindProtect
       `(UnwindProtect ,(tl-emit--prune-form (nth 1 form) nil)
                       ,(tl-emit--prune-form (nth 2 form) nil)))
      ('Delay
       `(Delay ,(tl-emit--prune-form (nth 1 form) 'lambda)))
      ('if
       (let ((test (tl-emit--prune-form (nth 1 form) loop-p))
             (then (tl-emit--prune-form (nth 2 form) loop-p))
             (else (tl-emit--prune-form (nth 3 form) loop-p)))
         (cond ((memq test '(t True)) then)
               ((memq test '(nil False)) else)
               (t `(if ,test ,then ,else)))))
      (_
       (cons (car form)
             (mapcar (lambda (e) (tl-emit--prune-form e loop-p))
                     (cdr form)))))))


(defun tl-emit--guard-test (body)
  "Return BODY's %guard dispatch test, or t when unguarded."
  (if (eq (car-safe body) '%guard) (nth 1 body) t))

(defun tl-emit--strip-guard (body)
  "Return BODY without its %guard marker, if any."
  (if (eq (car-safe body) '%guard) (nth 2 body) body))

(defun tl-emit--pattern-compile (pat value ctx seen binds)
  "Compile surface pattern PAT against VALUE.
Return (TEST . BINDS), where TEST is a safe elisp test expression --
it never extracts a field before checking the shape -- and BINDS is
the accumulated alist of (NAME . EXPR) body bindings.  SEEN maps a
pattern variable already bound to the extraction expression that bound
it, so a repeated variable tests equality with the first occurrence.
CTX supplies constructor arities and the names visible to literal and
guard expressions."
  (cond
   ((eq pat '_) (cons t binds))
   ((numberp pat) (cons `(equal ,value ,pat) binds))
   ((stringp pat) (cons `(equal ,value ,pat) binds))
   ((eq pat 'True) (cons `(eq ,value t) binds))
   ((eq pat 'False) (cons `(eq ,value nil) binds))
   ((symbolp pat)
    (let ((first (gethash pat seen)))
      (cond
       (first (cons `(equal ,first ,value) binds))
       ((tl-emit--ctor-arity pat ctx)
        (cons `(eq ,value ',(tl-emit--var-name pat)) binds))
       (t
        (puthash pat value seen)
        (cons t (cons (cons pat value) binds))))))
   ((and (consp pat) (eq (car pat) :literal))
    (cons `(equal ,value ,(tl-emit--expr (cadr pat) ctx)) binds))
   ((and (consp pat) (eq (car pat) :dot))
    (cons `(equal ,value ,(tl-emit--expr (cadr pat) ctx)) binds))
   ((and (consp pat) (eq (car pat) :lambda))
    (let* ((name (cadr pat))
           (first (gethash name seen)))
      (if first
          (cons `(equal ,first ,value) binds)
        (puthash name value seen)
        (cons t (cons (cons name value) binds)))))
   ((and (consp pat) (eq (car pat) 'guard))
    (let* ((r (tl-emit--pattern-compile (nth 1 pat) value ctx seen binds))
           (binds1 (cdr r))
           (gctx (tl-emit--ctx-extend
                  ctx (mapcar (lambda (b) (tl-emit--var-name (car b)))
                              binds1))))
      (cons `(and ,(car r)
                  (let* ,(mapcar (lambda (b)
                                   (list (tl-emit--var-name (car b))
                                         (cdr b)))
                                 binds1)
                    ,(tl-emit--expr (nth 2 pat) gctx)))
            binds1)))
   ((and (consp pat) (eq (car pat) 'and))
    (let ((test t) (binds1 binds))
      (dolist (p (cdr pat))
        (let ((r (tl-emit--pattern-compile p value ctx seen binds1)))
          (setq test (if (eq test t) (car r) `(and ,test ,(car r)))
                binds1 (cdr r))))
      (cons test binds1)))
   ((and (consp pat) (memq (car pat) '(or :rest)))
    (signal 'termlisp-emit-error
            (list (format "Pattern form not yet supported: %S" pat))))
   ((consp pat)
    (let* ((head (car pat))
           (subs (cdr pat))
           (arity (tl-emit--ctor-arity head ctx)))
      (unless arity
        (signal 'termlisp-emit-error
                (list (format "Unknown constructor in pattern: %S" head))))
      (if (null subs)
          (cons `(eq ,value ',(tl-emit--var-name head)) binds)
        (let ((test `(and (consp ,value)
                          (eq (car ,value) ',(tl-emit--var-name head))))
              (binds1 binds)
              (i 0))
          (dolist (sub subs)
            (let ((r (tl-emit--pattern-compile
                      sub `(nth ,(1+ i) ,value) ctx seen binds1)))
              (setq test `(and ,test ,(car r))
                    binds1 (cdr r)
                    i (1+ i))))
          (cons test binds1)))))
   (t (signal 'termlisp-emit-error
              (list (format "Bad pattern: %S" pat))))))

(defun tl-emit--pattern-params (clause)
  "Return CLAUSE's parameters normalized, without a rest parameter."
  (let ((params (tl-params-normalize (cdr (nth 1 clause)))))
    (when (cl-some (lambda (p) (and (consp p) (eq (car p) :rest))) params)
      (signal 'termlisp-emit-error
              (list (format "Rest parameters not yet supported in %s"
                            (tl-emit--define-name (nth 1 clause))))))
    params))

(defun tl-emit--pattern-branch (clause vars ctx)
  "Return (TEST . FORM) for CLAUSE over VARS.
TEST decides the clause, binding nothing outside itself; FORM is the
clause body with its pattern variables bound.  CTX supplies the
emitter state."
  (let* ((params (tl-emit--pattern-params clause))
         (seen (make-hash-table :test #'eq))
         (test t)
         (binds nil)
         (i 0))
    (dolist (p params)
      (let ((r (tl-emit--pattern-compile p (nth i vars) ctx seen binds)))
        (setq test (if (eq test t) (car r) `(and ,test ,(car r)))
              binds (cdr r)))
      (setq i (1+ i)))
    (let* ((names (mapcar (lambda (b) (tl-emit--var-name (car b))) binds))
           (bctx (tl-emit--ctx-extend ctx names))
           (guard (tl-emit--guard-test (nth 2 clause)))
           (body (tl-emit--expr (tl-emit--strip-guard (nth 2 clause)) bctx))
           (form (if binds
                     `(let* ,(mapcar (lambda (b)
                                       (list (tl-emit--var-name (car b))
                                             (cdr b)))
                                     binds)
                        ,body)
                   body)))
      (when (not (eq guard t))
        (setq test (if (eq test t) guard `(and ,test ,guard))))
      (cons test form))))

(defun tl-emit--pattern-dispatch (name clauses ctx)
  "Emit a nested-if dispatcher for same-arity CLAUSES of NAME.
Each clause is tried in source order; a non-matching call reports
`No applicable clause'."
  (let* ((vars (cl-loop for i below (length (tl-emit--pattern-params
                                            (car clauses)))
                        collect (intern (format "%%p%d" i))))
         (chain `(error "No applicable clause for %s" ',name)))
    (dolist (clause (reverse clauses))
      (let ((branch (tl-emit--pattern-branch clause vars ctx)))
        (setq chain `(if ,(car branch) ,(cdr branch) ,chain))))
    `(let* ,(cl-loop for v in vars for i from 0
                     collect (list v `(nth ,i tl-args)))
       ,chain)))

(defun tl-emit--define (name clauses ctx)
  (pcase clauses
    (`((define (,name . ,params) ,body))
     (if (cl-every #'symbolp params)
         (let ((rparams (mapcar #'tl-emit--var-name params)))
           (tl-emit--tco-defun
            `(defun ,name ,rparams
               ,(tl-emit--expr (tl-emit--strip-guard body)
                               (tl-emit--ctx-extend ctx rparams)))))
       (tl-emit--multi-define name clauses ctx)))
    (`((define ,name ,body))
     (let ((value (tl-emit--expr (tl-emit--strip-guard body) ctx)))
       (if (tl-emit--lambda-p value)
           (tl-emit--tco-defun
            `(defun ,name ,(nth 1 value) ,(nth 2 value)))
         `(defconst ,name ,value))))
    ;; Overloaded definitions: dispatch on argument count, and on
    ;; the lowering's type guards or the clause patterns.
    ((pred (lambda (cs)
             (and (> (length cs) 1)
                  (cl-every (lambda (c)
                              (and (eq (car-safe c) 'define)
                                   (consp (nth 1 c))))
                            cs))))
     (tl-emit--multi-define name clauses ctx))
    (_ (signal 'termlisp-emit-error
               (list (format "Multiple clauses for %s not yet supported"
                             name))))))

(defun tl-emit--multi-define (name clauses ctx)
  "Emit an arity-dispatching defun for CLAUSES under NAME.
Clauses may carry patterns and a %guard marker from the lowering;
clauses sharing an arity dispatch on their patterns and guards, in
source order."
  (let ((by-arity (make-hash-table))
        (order nil))
    (dolist (clause clauses)
      (let ((arity (length (tl-emit--pattern-params clause))))
        (push clause (gethash arity by-arity))
        (unless (memq arity order)
          (push arity order))))
    (let ((pcases
           (mapcar
            (lambda (arity)
              `(,arity
                ,(tl-emit--pattern-dispatch
                  name (nreverse (gethash arity by-arity)) ctx)))
            (nreverse order))))
      `(defun ,name (&rest tl-args)
         (pcase (length tl-args)
           ,@pcases
           (_ (error "No applicable clause for %s" ',name)))))))

;;; Tail self-call optimization
;;
;; A self-call in tail position (nothing evaluates after it on the path
;; to the function's return) is rewritten to rebind the parameters from
;; a fresh argument vector and loop, so tail recursion runs in constant
;; stack.  The function's parameters are re-`let' -bound each iteration
;; from that vector; the vector slot starts as the entry arguments and
;; is cleared at the top of every iteration, so a tail-call site only
;; has to store the next arguments to request another iteration.

(defun tl-emit--tco-defun (form)
  "Return FORM with its self tail calls turned into a loop, if any.
FORM is an emitted `defun'."
  (let* ((name (nth 1 form))
         (params (nth 2 form))
         (body (nth 3 form)))
    (if (tl-emit--tco-site-p name body)
        (tl-emit--tco-wrap name params (tl-emit--tco name body))
      form)))

(defun tl-emit--tco-site-p (name form)
  "Non-nil if FORM contains a call to NAME in tail position.
Only value-flow tail positions are considered: branches of `if', the
last element of `progn'/`and'/`or'/`let' bodies, and `catch' bodies.
Conditions, binding initializers, and `lambda' bodies are not."
  (cond ((not (consp form)) nil)
        ((eq (car form) name) t)
        ((memq (car form) '(quote lambda)) nil)
        ((eq (car form) 'if)
         (or (tl-emit--tco-site-p name (nth 2 form))
             (and (> (length form) 3)
                  (tl-emit--tco-site-p name (nth 3 form)))))
        ((memq (car form) '(progn and or))
         (tl-emit--tco-site-p name (car (last form))))
        ((memq (car form) '(let let*))
         (tl-emit--tco-site-p name (car (last form))))
        ((eq (car form) 'catch)
         (tl-emit--tco-site-p name (nth 2 form)))
        (t nil)))

(defun tl-emit--tco (name form)
  "Replace tail-position calls to NAME in FORM with a loop restart."
  (cond ((not (consp form)) form)
        ((eq (car form) name)
         `(setq tl-tco-args (vector ,@(cdr form))))
        ((memq (car form) '(quote lambda)) form)
        ((eq (car form) 'if)
         (if (> (length form) 3)
             `(if ,(nth 1 form)
                  ,(tl-emit--tco name (nth 2 form))
                ,(tl-emit--tco name (nth 3 form)))
           `(if ,(nth 1 form) ,(tl-emit--tco name (nth 2 form)))))
        ((memq (car form) '(progn and or))
         `(,(car form) ,@(butlast (cdr form))
           ,(tl-emit--tco name (car (last form)))))
        ((memq (car form) '(let let*))
         `(,(car form) ,(nth 1 form)
           ,@(append (butlast (cddr form))
                     (list (tl-emit--tco name (car (last form)))))))
        ((eq (car form) 'catch)
         `(catch ,(nth 1 form) ,(tl-emit--tco name (nth 2 form))))
        (t form)))

(defun tl-emit--tco-wrap (name params body)
  "Build a `defun' for NAME whose BODY restarts on tail self calls.
PARAMS is the parameter list; BODY is the rewritten body."
  (let ((binds (cl-loop for p in params
                        for i from 0
                        collect `(,p (aref tl-tco-args ,i)))))
    `(defun ,name ,params
       (let ((tl-tco-args (vector ,@params))
             (tl-tco-ret nil))
         (while tl-tco-args
           (setq tl-tco-ret
                 (let ,binds
                   (setq tl-tco-args nil)
                   ,body)))
         tl-tco-ret))))

(defun tl-emit--expr (expr ctx)
  (cond ((numberp expr) expr)
        ((stringp expr) expr)
        ((symbolp expr) (tl-emit--symbol expr ctx))
        ((not (consp expr))
         (signal 'termlisp-emit-error
                 (list (format "Not an expression: %S" expr))))
        ((eq (car expr) 'quote) expr)
        ((eq (car expr) 'if)
         (unless (= (length expr) 4)
           (signal 'termlisp-emit-error
                   (list (format "if expects 3 arguments: %S" expr))))
         `(if ,(tl-emit--expr (nth 1 expr) ctx)
              ,(tl-emit--expr (nth 2 expr) ctx)
            ,(tl-emit--expr (nth 3 expr) ctx)))
        ((eq (car expr) 'lambda)
         (let ((params (nth 1 expr))
               (body (cddr expr)))
           (unless (= (length body) 1)
             (signal 'termlisp-emit-error
                     (list "Lambda with multiple body expressions")))
           (if (cl-every #'symbolp params)
               (let ((rparams (mapcar #'tl-emit--var-name params)))
                 `(lambda ,rparams
                    ,(tl-emit--expr (car body)
                                    (tl-emit--ctx-extend ctx rparams))))
             (let* ((synthetic (list 'define (cons '%lambda params)
                                     (car body)))
                    (emitted (tl-emit--multi-define
                              '%lambda (list synthetic) ctx)))
               `(lambda (&rest tl-args) ,(nth 3 emitted))))))
        ;; Statement forms emitted by the Aldor loop lowering.  `Let'
        ;; uses let* so a loop variable can seed a direction flag in a
        ;; later binding of the same form.
        ((eq (car expr) 'Seq)
         (cons 'progn (mapcar (lambda (e) (tl-emit--expr e ctx))
                              (cdr expr))))
        ((eq (car expr) 'Let)
         (unless (>= (length expr) 2)
           (signal 'termlisp-emit-error
                   (list (format "Let expects bindings: %S" expr))))
         (let ((ctx1 ctx)
               (binds nil))
           (dolist (b (nth 1 expr))
             (unless (and (consp b) (= (length b) 2)
                          (symbolp (car b)))
               (signal 'termlisp-emit-error
                       (list (format "Bad Let binding: %S" b))))
             (let ((name (tl-emit--var-name (car b))))
               (push (list name (tl-emit--expr (cadr b) ctx1)) binds)
               ;; A bound name may hold a function value; calls to it
               ;; must go through funcall.
               (setq ctx1 (tl-emit--ctx-extend ctx1 (list name)))))
           `(let* ,(nreverse binds)
              ,@(mapcar (lambda (e) (tl-emit--expr e ctx1))
                        (cddr expr)))))
        ((eq (car expr) 'While)
         (unless (>= (length expr) 2)
           (signal 'termlisp-emit-error
                   (list (format "While expects a condition: %S" expr))))
         `(while ,(tl-emit--expr (nth 1 expr) ctx)
            ,@(mapcar (lambda (e) (tl-emit--expr e ctx)) (cddr expr))))
        ((eq (car expr) 'Setq)
         (unless (and (= (length expr) 3) (symbolp (nth 1 expr)))
           (signal 'termlisp-emit-error
                   (list (format "Bad Setq: %S" expr))))
         `(setq ,(tl-emit--var-name (nth 1 expr))
                ,(tl-emit--expr (nth 2 expr) ctx)))
        ((eq (car expr) 'Catch)
         (unless (and (= (length expr) 3) (symbolp (nth 1 expr)))
           (signal 'termlisp-emit-error
                   (list (format "Bad Catch: %S" expr))))
         `(catch ',(nth 1 expr) ,(tl-emit--expr (nth 2 expr) ctx)))
        ((eq (car expr) 'UnwindProtect)
         (unless (= (length expr) 3)
           (signal 'termlisp-emit-error
                   (list (format "Bad UnwindProtect: %S" expr))))
         `(unwind-protect
              ,(tl-emit--expr (nth 1 expr) ctx)
            ,(tl-emit--expr (nth 2 expr) ctx)))
        ((eq (car expr) 'Delay)
         (unless (= (length expr) 2)
           (signal 'termlisp-emit-error
                   (list (format "Bad Delay: %S" expr))))
         (let ((done (make-symbol "delay-done"))
               (value (make-symbol "delay-value")))
           `(let ((,done nil) (,value nil))
              (lambda ()
                (unless ,done
                  (setq ,value ,(tl-emit--expr (nth 1 expr) ctx)
                        ,done t))
                ,value))))
        ((eq (car expr) 'Force)
         (unless (= (length expr) 2)
           (signal 'termlisp-emit-error
                   (list (format "Bad Force: %S" expr))))
         `(funcall ,(tl-emit--expr (nth 1 expr) ctx)))
        ((eq (car expr) 'Break)
         (unless (= (length expr) 1)
           (signal 'termlisp-emit-error
                   (list (format "Bad Break: %S" expr))))
         `(throw 'tl-loop-break nil))
        ((eq (car expr) 'Iterate)
         (unless (= (length expr) 1)
           (signal 'termlisp-emit-error
                   (list (format "Bad Iterate: %S" expr))))
         `(throw 'tl-loop-next nil))
        ((eq (car expr) 'Throw)
         (unless (and (= (length expr) 3) (symbolp (nth 1 expr)))
           (signal 'termlisp-emit-error
                   (list (format "Bad Throw: %S" expr))))
         `(throw ',(nth 1 expr) ,(tl-emit--expr (nth 2 expr) ctx)))
        ;; Arrays are plain vectors: new makes one, reads and writes
        ;; use aref/aset (aset returns the stored value, matching the
        ;; value of an assignment).
        ((eq (car expr) 'NewArray)
         (unless (= (length expr) 3)
           (signal 'termlisp-emit-error
                   (list (format "Bad NewArray: %S" expr))))
         ;; One extra slot: PrimitiveArray is 0-based with no bound
         ;; checking, so a program may legitimately touch index N of a
         ;; `new N' array (sieve writes the composite N).  The spare
         ;; slot keeps such accesses in range.
         `(make-vector (1+ ,(tl-emit--expr (nth 1 expr) ctx))
                       ,(tl-emit--expr (nth 2 expr) ctx)))
        ;; A tuple argument is spread over the callee's parameters.
        ((eq (car expr) 'ApplyTuple)
         (unless (= (length expr) 3)
           (signal 'termlisp-emit-error
                   (list (format "Bad ApplyTuple: %S" expr))))
         `(apply ,(tl-emit--expr (nth 1 expr) ctx)
                 (append ,(tl-emit--expr (nth 2 expr) ctx) nil)))
        ((eq (car expr) 'ArrayRef)
         (unless (= (length expr) 3)
           (signal 'termlisp-emit-error
                   (list (format "Bad ArrayRef: %S" expr))))
         `(aref ,(tl-emit--expr (nth 1 expr) ctx)
                ,(tl-emit--expr (nth 2 expr) ctx)))
        ((eq (car expr) 'ArraySet)
         (unless (= (length expr) 4)
           (signal 'termlisp-emit-error
                   (list (format "Bad ArraySet: %S" expr))))
         `(aset ,(tl-emit--expr (nth 1 expr) ctx)
                ,(tl-emit--expr (nth 2 expr) ctx)
                ,(tl-emit--expr (nth 3 expr) ctx)))
        ;; An Array-typed bracket literal builds a Cons chain first,
        ;; then converts it to the vector that Array represents.
        ;; `ref e' builds a one-slot mutable cell.
        ((eq (car expr) 'NewRef)
         (unless (= (length expr) 2)
           (signal 'termlisp-emit-error
                   (list (format "Bad NewRef: %S" expr))))
         `(vector ,(tl-emit--expr (nth 1 expr) ctx)))
        ((eq (car expr) 'ListToVector)
         (unless (= (length expr) 2)
           (signal 'termlisp-emit-error
                   (list (format "Bad ListToVector: %S" expr))))
         `(tl-list-to-vector ,(tl-emit--expr (nth 1 expr) ctx)))
        (t (tl-emit--app expr ctx))))

(defun tl-emit--symbol (sym ctx)
  (setq sym (tl-emit--var-name sym))
  (cond ((eq sym 'True) t)
        ((eq sym 'False) nil)
        ;; A local variable shadows any function or constructor of
        ;; the same name, as in Aldor.
        ((memq sym (tl-emit-ctx-locals ctx))
         sym)
        ((gethash sym (tl-emit-ctx-functions ctx))
         (list 'function sym))
        ((let ((arity (tl-emit--ctor-arity sym ctx)))
           (and arity (zerop arity)))
         (list 'quote sym))
        (t sym)))

(defun tl-emit--app (expr ctx)
  (let ((head (car expr))
        (args (mapcar (lambda (arg) (tl-emit--expr arg ctx))
                      (cdr expr))))
    (when (symbolp head)
      (setq head (tl-emit--var-name head)))
    (if (not (symbolp head))
        ;; A computed function value: call it with funcall.
        (cons 'funcall (cons (tl-emit--expr head ctx) args))
      (if (memq head (tl-emit-ctx-locals ctx))
          ;; A parameter applied as a function: call its value.
          `(funcall ,head ,@args)
        (pcase head
        ('and `(and ,@args))
        ('or `(or ,@args))
        ('not (unless (= (length args) 1)
                (signal 'termlisp-emit-error
                        (list (format "not expects 1 argument: %S" expr))))
              `(not ,@args))
        ('eq (tl-emit--binary 'equal args expr))
        ('neq (tl-emit--binary (lambda (a b) `(not (equal ,a ,b)))
                               args expr))
        ;; List operations on (Cons h t)/Nil data, inlined so the
        ;; output stays standalone -- unless the program defines its
        ;; own operations of that name, which then win.
        ('first (if (gethash 'first (tl-emit-ctx-functions ctx))
                    (cons head args)
                  (tl-emit--unary 'cadr args expr)))
        ('rest (if (gethash 'rest (tl-emit-ctx-functions ctx))
                   (cons head args)
                 (tl-emit--unary 'caddr args expr)))
        ('empty? (if (gethash 'empty? (tl-emit-ctx-functions ctx))
                     (cons head args)
                   (tl-emit--unary (lambda (a) `(eq ,a 'Nil)) args expr)))
        ;; Internal walks over generator-built Cons lists: always
        ;; inlined, whatever the program defines.
        ('ListFirst (tl-emit--unary 'cadr args expr))
        ('ListRest (tl-emit--unary 'caddr args expr))
        ('ListEmpty (tl-emit--unary (lambda (a) `(eq ,a 'Nil)) args expr))
        ;; Integer predicates from the Boolean view.
        ('zero? (tl-emit--unary (lambda (a) `(zerop ,a)) args expr))
        ('even? (tl-emit--unary (lambda (a) `(zerop (mod ,a 2))) args expr))
        ('odd? (tl-emit--unary (lambda (a) `(not (zerop (mod ,a 2))))
                               args expr))
        ;; Aldor quo truncates toward zero, like elisp truncate.
        ('quo (tl-emit--binary (lambda (a b) `(truncate ,a ,b)) args expr))
        ;; Records and unions become plain vectors: a record holds its
        ;; fields at declaration indices, a union holds [tag payload].
        ('Record (tl-emit--min-args 1 args expr)
                 `(vector ,@args))
        ('Union (unless (= (length args) 2)
                  (signal 'termlisp-emit-error
                          (list (format "expected 2 arguments: %S" expr))))
                `(vector ,@args))
        ('Field (tl-emit--binary 'aref args expr))
        ('FieldSet (unless (= (length args) 3)
                     (signal 'termlisp-emit-error
                             (list (format "expected 3 arguments: %S" expr))))
                    ;; Records are mutable: update the field in place so
                    ;; aliases observe the change, and return the record.
                    `(let ((rec ,(nth 0 args)))
                       (aset rec ,(nth 1 args) ,(nth 2 args))
                       rec))
        ('UnionCase (tl-emit--binary
                     (lambda (u idx) `(eq (aref ,u 0) ,idx))
                     args expr))
        (_ (if (tl-emit--ctor-arity head ctx)
               (if (null args)
                   (list 'quote head)
                 (cons 'list (cons (list 'quote head) args)))
             (cons head args))))))))

(defun tl-emit--binary (op args expr)
  (unless (= (length args) 2)
    (signal 'termlisp-emit-error
            (list (format "expected 2 arguments: %S" expr))))
  (if (symbolp op)
      (cons op args)
    (apply op args)))

(defun tl-emit--min-args (n args expr)
  "Signal an error unless ARGS has at least N elements."
  (when (< (length args) n)
    (signal 'termlisp-emit-error
            (list (format "expected at least %d arguments: %S" n expr)))))

(defun tl-emit--unary (op args expr)
  (unless (= (length args) 1)
    (signal 'termlisp-emit-error
            (list (format "expected 1 argument: %S" expr))))
  (if (symbolp op)
      (cons op args)
    (funcall op (car args))))

(provide 'termlisp-emit)
;;; termlisp-emit.el ends here
