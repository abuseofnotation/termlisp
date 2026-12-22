;;; aldor-test.el --- tests for the Aldor frontend and emitter -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Code:

(require 'ert)
(require 'termlisp)
;; The Makefile's `test' target loads only this one file, so every other
;; suite registers itself from here instead of being named on the command
;; line.  `LOAD_PATH' already carries `-L test'.
(require 'test-support)
(require 'aldor-parse-test)
(require 'corpus)
(require 'aldor-prep-test)
(require 'aldor-builtin-test)
(require 'aldor-macro-test)
(require 'aldor-scope-test)
(require 'aldor-property-test)
(require 'aldor-perf-test)
(require 'source-test)
(require 'layering-test)
(require 'macro-test)
(require 'prelude-test)
(require 'curry-howard-test)
(require 'nbe-test)
(require 'graph-rewrite-test)
(require 'preserve-test)
(require 'kind-preserve-test)
(require 'rewrite-form-test)

;; Generated programs redefine elisp builtins (`cons', `apply', `sort'
;; ...).  Letting `defalias' install byte-compiler trampolines then
;; re-enters code that already calls the shadowed name.  Skip
;; trampolines while evaluating generated forms; interpreted eval
;; needs none.
(when (fboundp 'comp-subr-trampoline-install)
  (advice-add 'comp-subr-trampoline-install :override #'ignore))

(defun tl-test--triple ()
  "An ABN triple for: f(n: Integer): Integer == if n < 0 then 1 else n"
  (list
   '(|Define|
     (|Declare| (|Id| (|syme| |ref| . 0)) (|Id| (|syme| |ref| . 1)))
     (|Lambda|
      (|Comma| (|Declare| (|Id| (|syme| |ref| . 2)) (|Id| (|syme| |ref| . 1))))
      (|Id| (|syme| |ref| . 1))
      (|If|
       (|Test| (|Apply| (|Id| (|syme| |ref| . 3))
                        (|Id| (|syme| |ref| . 2))
                        (|LitInteger| "0")))
       (|LitInteger| "1")
       (|Id| (|syme| |ref| . 2)))))
   (vector '((|name| . |f|) (|type| |ref| . 0))
           '((|name| . |Integer|))
           '((|name| . |n|) (|type| |ref| . 0))
           '((|name| . <)))
   (vector '(|Id| (|state| . "tposs") (|name| . |Integer|)))))

(ert-deftest tl-abn-resolve-splices-syme ()
  (let* ((abn (tl-abn-resolve (tl-test--triple)))
         (tree (tl-abn-tree abn))
         (decl (nth 1 tree))
         (id (nth 1 decl)))
    (should (eq (car tree) 'Define))
    (should (eq (tl-abn-id-name id) 'f))
    (should (= (length (tl-abn-symes abn)) 4))
    (should (eq (car (tl-abn-syme-type abn (tl-abn-id-syme id)))
                'Id))))

(ert-deftest tl-aldor-lower-define ()
  (let ((forms (tl-aldor-lower (tl-abn-resolve (tl-test--triple)))))
    (should (equal forms '((define (f n) (if (< n 0) 1 n)))))))

(ert-deftest tl-emit-eval-lowered ()
  (let ((el (tl-emit-program (tl-aldor-lower (tl-abn-resolve (tl-test--triple))))))
    (should (equal el '((defun f (n) (if (< n 0) 1 n)))))
    (eval (car el) t)
    (should (equal (funcall 'f 5) 5))
    (should (equal (funcall 'f -5) 1))))

(ert-deftest tl-emit-constructors ()
  (let ((el (tl-emit-program
             '((datatype Maybe (Nothing) (Just a))
               (define none Nothing)
               (define (wrap v) (Just v))
               (define two (Just 2))))))
    (should (equal el '((defconst none 'Nothing)
                        (defun wrap (v) (list 'Just v))
                        (defconst two (list 'Just 2)))))))

(ert-deftest tl-emit-boolean-and-ops ()
  (let ((el (tl-emit-program
             '((define (testop x) (if (<= x 0) True False))
               (define (loopy x) (and (not (= x 1)) (or (< x 5) True)))))))
    (should (equal el '((defun testop (x) (if (<= x 0) t nil))
                        (defun loopy (x)
                          (and (not (= x 1)) (or (< x 5) t))))))))

(ert-deftest tl-emit-recursion ()
  (let ((el (tl-emit-program
             '((define (tlfib n) (if (< n 2) n (+ (tlfib (- n 1)) (tlfib (- n 2)))))))))
    (eval (car el) t)
    (should (equal (funcall 'tlfib 10) 55))))

(ert-deftest tl-aldor-e2e-fib ()
  (skip-unless (tl-aldor-available-p))
  (let* ((dir (make-temp-file "tl-aldor-e2e" t))
         (as-file (expand-file-name "fib.as" dir))
         (el-file (expand-file-name "fib.el" dir)))
    (unwind-protect
        (progn
          (with-temp-file as-file
            (insert "#include \"fricas\"\n"
                    "import from Integer, Boolean;\n"
                    "\n"
                    "fib(n: Integer): Integer ==\n"
                    "    if n < 2 then n else fib(n - 1) + fib(n - 2);\n"
                    "\n"
                    "sumTo(n: Integer): Integer ==\n"
                    "    if n <= 0 then 0 else n + sumTo(n - 1);\n"))
          (let ((source (tl-aldor-compile-file as-file :output el-file)))
            (should (file-exists-p el-file))
            (should (string-match-p "(defun fib " source))
            (should (string-match-p "(defun sumTo " source))
            (with-temp-buffer
              (insert-file-contents el-file)
              (condition-case nil
                  (while t (eval (read (current-buffer)) t))
                (end-of-file nil)))
            (should (equal (funcall 'fib 10) 55))
            (should (equal (funcall 'fib 15) 610))
            (should (equal (funcall 'sumTo 100) 5050))))
      (delete-directory dir t))))

(ert-deftest tl-aldor-e2e-try-select-never ()
  "Try, raise, finally, select, and never from real axllib source."
  (skip-unless
   (and (tl-aldor-available-p)
        (file-exists-p
         (expand-file-name "~/.local/share/lib/libaxllib.al"))))
  (let ((source
         (tl-test--compile-load
          "exc"
          (concat "#include \"axllib\"\n"
                  "import from SingleInteger, Boolean;\n"
                  "\n"
                  "define Boom: Category == with;\n"
                  "Boom: Boom@Category == add;\n"
                  "\n"
                  "f(n: SingleInteger): SingleInteger == {\n"
                  "  n = 0 => throw Boom;\n"
                  "  n\n"
                  "}\n"
                  "\n"
                  "g(n: SingleInteger): SingleInteger == {\n"
                  "  try f(n) catch E in {\n"
                  "    E has Boom => -1;\n"
                  "    n\n"
                  "  }\n"
                  "}\n"
                  "\n"
                  "h(n: SingleInteger): SingleInteger == {\n"
                  "  try f(n) catch E in {\n"
                  "    E has Boom => -1;\n"
                  "    n\n"
                  "  } finally {\n"
                  "    99\n"
                  "  }\n"
                  "}\n"
                  "\n"
                  "sel(n: SingleInteger): SingleInteger == {\n"
                  "  select n in {\n"
                  "    0 => 10;\n"
                  "    1 => 20;\n"
                  "    30\n"
                  "  }\n"
                  "}\n"
                  "\n"
                  "chk(n: SingleInteger): SingleInteger == {\n"
                  "  n = 3 => never;\n"
                  "  n\n"
                  "}\n")
          "axllib")))
    (should (string-match-p "catch 'tl-raise" source))
    (should (string-match-p "unwind-protect" source))
    (should (string-match-p "(error \"never\")" source))
    (should (equal (funcall 'g 0) -1))
    (should (equal (funcall 'g 5) 5))
    (should (equal (funcall 'h 0) -1))
    (should (equal (funcall 'h 5) 5))
    (should (equal (funcall 'sel 0) 10))
    (should (equal (funcall 'sel 1) 20))
    (should (equal (funcall 'sel 9) 30))
    (should (equal (funcall 'chk 2) 2))
    (should-error (funcall 'chk 3) :type 'error)))

(ert-deftest tl-aldor-e2e-tail ()
  "Self tail calls from real .as compile to loops with constant stack."
  (skip-unless (tl-aldor-available-p))
  (let* ((dir (make-temp-file "tl-aldor-tail" t))
         (as-file (expand-file-name "tail.as" dir))
         (el-file (expand-file-name "tail.el" dir)))
    (unwind-protect
        (progn
          (with-temp-file as-file
            (insert "#include \"fricas\"\n"
                    "import from Integer, Boolean;\n"
                    "\n"
                    "tailSum(n: Integer, acc: Integer): Integer ==\n"
                    "    if n <= 0 then acc else tailSum(n - 1, acc + n);\n"))
          (let ((source (tl-aldor-compile-file as-file :output el-file)))
            (should (string-match-p "(defun tailSum " source))
            (should (string-match-p "tl-tco-args" source))
            (with-temp-buffer
              (insert-file-contents el-file)
              (condition-case nil
                  (while t (eval (read (current-buffer)) t))
                (end-of-file nil))))
          (should (equal (funcall 'tailSum 100 0) 5050))
          (should (equal (funcall 'tailSum 100000 0) 5000050000)))
      (delete-directory dir t))))

(ert-deftest tl-aldor-e2e-byte-compile ()
  (skip-unless (tl-aldor-available-p))
  (let* ((dir (make-temp-file "tl-aldor-elc" t))
         (as-file (expand-file-name "cnt.as" dir))
         (el-file (expand-file-name "cnt.el" dir)))
    (unwind-protect
        (progn
          (with-temp-file as-file
            (insert "#include \"fricas\"\n"
                    "import from Integer, Boolean;\n"
                    "countdown(n: Integer): Integer ==\n"
                    "    if n <= 0 then 0 else countdown(n - 1);\n"))
          (tl-aldor-compile-file as-file :output el-file :byte-compile t)
          (should (file-exists-p (concat el-file "c")))
          (load (concat el-file "c") nil t)
          (should (equal (funcall 'countdown 50) 0)))
      (delete-directory dir t))))

(ert-deftest tl-aldor-lower-error-on-sequence ()
  (let* ((triple (list '(|Define|
                          (|Declare| (|Id| (|syme| |ref| . 0))
                                     (|Id| (|syme| |ref| . 1)))
                          (|Lambda|
                           (|Comma|)
                           (|Id| (|syme| |ref| . 1))
                           (|Sequence|
                            (|LitInteger| "1")
                            (|LitInteger| "2"))))
                       (vector '((|name| . |f|) (|type| |ref| . 0))
                               '((|name| . |Integer|)))
                       (vector '(|Id| (|state| . "tposs") (|name| . |Integer|))))))
    (should-error (tl-aldor-lower (tl-abn-resolve triple))
                  :type 'termlisp-aldor-error)))

;;; Reader

(ert-deftest tl-abn-escape-pipes ()
  (let ((form (read (tl-abn--escape-pipes "(|name| . |#1|)"))))
    (should (eq (car form) 'name))
    (should (symbolp (cdr form)))
    (should (equal (symbol-name (cdr form)) "#1")))
  (should (equal (read (tl-abn--escape-pipes "(|syme| |ref| . 3)"))
                 '(syme ref . 3)))
  ;; Bars inside string literals are not escapes.
  (should (equal (read (tl-abn--escape-pipes "(\"a|b\" |x|)"))
                 (list "a|b" 'x)))
  ;; Raw ? starts an Elisp character literal that eats the closing paren.
  (should (equal (read (tl-abn--escape-pipes "(|Declare| () (|Blank| ?))"))
                 (list 'Declare nil (list 'Blank (intern "?")))))
  ;; Aldor digit-name escapes (\1 = name 1) read via Elisp's backslash.
  (let ((form (read (tl-abn--escape-pipes "(|name| . \\1)"))))
    (should (equal (symbol-name (cdr form)) "1")))
  ;; A bar-quoted operator doubles its backslash in ABN.  The reader
  ;; must recover the single backslash of the source name `/\'.
  (let ((form (read (tl-abn--escape-pipes "(|name| . |/\\\\|)"))))
    (should (equal (symbol-name (cdr form)) "/\\")))
  ;; The same name through `tl-abn-read-file', the path the compiler uses.
  (let ((file (make-temp-file "tl-abn-pipe-" nil ".abn")))
    (unwind-protect
        (progn
          (with-temp-file file
            (insert "((|Id| (|name| . |/\\\\|)) () ())\n"))
          (should (equal (symbol-name
                          (tl-abn-id-name
                           (tl-abn-tree (tl-abn-read-file file))))
                         "/\\")))
      (delete-file file))))

(ert-deftest tl-abn-syme-refs ()
  "Exporter, original, and source-position refs resolve through ABN."
  (let* ((abn
          (tl-abn-resolve
           (list '(|Id| (|syme| |ref| . 0))
                 (vector '((|name| . |n|)
                           (|srcpos| "a.as" 2 3)
                           (|type| |ref| . 0)
                           (|original| |ref| . 1))
                         '((|name| . |n0|)
                           (|srcpos| "a.as" 1 2))
                         '((|name| . |n1|)
                           (|original| |ref| . 1)))
                 (vector '(|Id| (|name| . |Integer|))))))
         (syme (tl-abn-id-syme (tl-abn-tree abn)))
         (original (tl-abn-syme-original abn syme))
         (copy (tl-abn-syme-ref abn syme 'original)))
    (should (eq (tl-abn-syme-name syme) 'n))
    (should (eq (car (tl-abn-syme-type abn syme)) 'Id))
    (should (eq (tl-abn-syme-name original) 'n0))
    (should (eq copy original))
    (should (equal (tl-abn-syme-srcpos abn syme) '("a.as" 2 3)))
    ;; A copied syme with no position of its own falls back to the
    ;; original's position.
    (should (equal (tl-abn-syme-srcpos abn (aref (tl-abn-symes abn) 2))
                   '("a.as" 1 2)))))

;;; Sequence lowering: early exits, locals by substitution

(defun tl-test--block-triple ()
  "An ABN triple for a classify function with two early exits."
  (list
   '(|Define|
     (|Declare| (|Id| (|syme| |ref| . 0)) (|Id| (|syme| |ref| . 1)))
     (|Lambda|
      (|Comma| (|Declare| (|Id| (|syme| |ref| . 2)) (|Id| (|syme| |ref| . 1))))
      (|Id| (|syme| |ref| . 1))
      (|Sequence|
       (|Exit|
        (|Test| (|Apply| (|Id| (|syme| |ref| . 3))
                         (|Id| (|syme| |ref| . 2))
                         (|LitInteger| "10")))
        (|LitInteger| "2"))
       (|Exit|
        (|Test| (|Apply| (|Id| (|syme| |ref| . 4))
                         (|Id| (|syme| |ref| . 2))
                         (|LitInteger| "0")))
        (|Apply| (|Id| (|syme| |ref| . 5)) (|LitInteger| "1")))
       (|LitInteger| "0"))))
   (vector '((|name| . |g|) (|type| |ref| . 0))
           '((|name| . |Integer|))
           '((|name| . |n|) (|type| |ref| . 0))
           '((|name| . >))
           '((|name| . <))
           '((|name| . -)))
   (vector '(|Id| (|state| . "tposs") (|name| . |Integer|)))))

(ert-deftest tl-aldor-lower-exit-chain ()
  (let ((forms (tl-aldor-lower (tl-abn-resolve (tl-test--block-triple)))))
    (should (equal forms
                   '((define (g n)
                       (if (> n 10) 2 (if (< n 0) (- 1) 0))))))))

(ert-deftest tl-aldor-lower-local-substitution ()
  "local s := 0; s := s + n; s  lowers to  (+ 0 n)."
  (let* ((triple
          (list
           '(|Define|
             (|Declare| (|Id| (|syme| |ref| . 0)) (|Id| (|syme| |ref| . 1)))
             (|Lambda|
              (|Comma|
               (|Declare| (|Id| (|syme| |ref| . 2)) (|Id| (|syme| |ref| . 1))))
              (|Id| (|syme| |ref| . 1))
              (|Sequence|
               (|Local|
                (|Assign|
                 (|Declare| (|Id| (|syme| |ref| . 3))
                            (|Id| (|syme| |ref| . 1)))
                 (|LitInteger| "0")))
               (|Assign|
                (|Id| (|syme| |ref| . 3))
                (|Apply| (|Id| (|syme| |ref| . 4))
                         (|Id| (|syme| |ref| . 3))
                         (|Id| (|syme| |ref| . 2))))
               (|Id| (|syme| |ref| . 3)))))
           (vector '((|name| . |g|) (|type| |ref| . 0))
                   '((|name| . |Integer|))
                   '((|name| . |n|) (|type| |ref| . 0))
                   '((|name| . |s|))
                   '((|name| . +)))
           (vector '(|Id| (|state| . "tposs") (|name| . |Integer|))))))
    (should (equal (tl-aldor-lower (tl-abn-resolve triple))
                   '((define (g n) (+ 0 n)))))))

(ert-deftest tl-aldor-lower-assign-to-parameter ()
  "A parameter is an assignable local: `n := 1; n' writes the argument."
  (let* ((triple
          (list
           '(|Define|
             (|Declare| (|Id| (|syme| |ref| . 0)) (|Id| (|syme| |ref| . 1)))
             (|Lambda|
              (|Comma|
               (|Declare| (|Id| (|syme| |ref| . 2)) (|Id| (|syme| |ref| . 1))))
              (|Id| (|syme| |ref| . 1))
              (|Sequence|
               (|Assign|
                (|Id| (|syme| |ref| . 2))
                (|LitInteger| "1"))
               (|Id| (|syme| |ref| . 2)))))
           (vector '((|name| . |g|) (|type| |ref| . 0))
                   '((|name| . |Integer|))
                   '((|name| . |n|) (|type| |ref| . 0)))
           (vector '(|Id| (|state| . "tposs") (|name| . |Integer|))))))
    (let ((forms (tl-aldor-lower (tl-abn-resolve triple))))
      (should (equal forms '((define (g n) (Seq (Setq n 1) n)))))
      (let ((el (tl-emit-program forms)))
        (should (equal el '((defun g (n) (progn (setq n 1) n)))))
        (eval (car el) t)
        (should (= (funcall 'g 5) 1))))))

(ert-deftest tl-aldor-lower-bracket ()
  "[1, 2] lowers to (Cons 1 (Cons 2 Nil))."
  (let* ((triple
          (list
           '(|Define|
             (|Declare| (|Id| (|syme| |ref| . 0)) (|Id| (|syme| |ref| . 1)))
             (|Lambda|
              (|Comma|)
              (|Id| (|syme| |ref| . 1))
              (|Apply| (|Id| (|syme| |ref| . 2))
                       (|LitInteger| "1")
                       (|LitInteger| "2"))))
           (vector '((|name| . |g|) (|type| |ref| . 0))
                   '((|name| . |Integer|))
                   '((|name| . bracket)))
           (vector '(|Id| (|state| . "tposs") (|name| . |Integer|))))))
    (should (equal (tl-aldor-lower (tl-abn-resolve triple))
                   '((define (g) (Cons 1 (Cons 2 Nil))))))))

;;; Emitter: list operations, applied parameters, default constructors

(ert-deftest tl-emit-list-ops ()
  (should (equal (tl-emit-program
                  '((define (hd l) (first l))
                    (define (tlf l) (rest l))
                    (define (emp l) (empty? l))))
                 '((defun hd (l) (cadr l))
                   (defun tlf (l) (caddr l))
                   (defun emp (l) (eq l 'Nil))))))

(ert-deftest tl-emit-internal-list-ops ()
  "ListFirst/ListRest/ListEmpty are the internal Cons-list walks:
always inlined, whatever the program defines."
  (should (equal (tl-emit-program
                  '((define (first l) (my-first l))
                    (define (revwalk l)
                      (Seq (Setq l (ListRest l))
                           (Setq l (ListFirst l))
                           (ListEmpty l)))))
                 '((defun first (l) (my-first l))
                   (defun revwalk (l)
                     (progn (setq l (caddr l))
                            (setq l (cadr l))
                            (eq l 'Nil)))))))

(ert-deftest tl-emit-user-list-ops-win ()
  "A program that defines first/rest/empty? itself keeps its own
definitions at call sites; the emitter's inlining stays off."
  (should (equal (tl-emit-program
                  '((define (first l) (my-first l))
                    (define (rest l) (my-rest l))
                    (define (empty? l) (my-empty l))
                    (define (use l)
                      (Seq (first l) (rest l) (empty? l)))))
                 '((defun first (l) (my-first l))
                   (defun rest (l) (my-rest l))
                   (defun empty? (l) (my-empty l))
                   (defun use (l)
                     (progn (first l) (rest l) (empty? l)))))))

(ert-deftest tl-emit-type-guard-dispatch ()
  "Two same-arity clauses dispatch on the lowering's %guard tests.
The %p<i> placeholders become bound to the actual arguments."
  (let* ((el (tl-emit-program
              '((define (pick t) (%guard (vectorp %p0) 'tuple-hit))
                (define (pick g)
                  (%guard (or (eq %p0 'Nil) (consp %p0)) 'gen-hit)))))
         (fn (car el)))
    (should (eq (car fn) 'defun))
    (should (string-match-p "vectorp %p0" (format "%S" fn)))
    (eval fn t)
    (should (equal (funcall 'pick (vector 1 2)) 'tuple-hit))
    (should (equal (funcall 'pick (list 'Cons 1 'Nil)) 'gen-hit))
    (should-error (funcall 'pick 7))))

(ert-deftest tl-emit-pattern-dispatch ()
  "Pattern parameters emit a real dispatcher, not an arglist pattern."
  (let* ((forms '((datatype List (Nil) (Cons a b))
                  (define (len Nil) 0)
                  (define (len (Cons x xs)) (+ 1 (len xs)))
                  (define (zero 0) 1)
                  (define (zero _) 0)
                  (define (head (Cons x xs)) x)
                  (define (head other) other)
                  (define (pos (guard (Cons x xs) (> x 0))) x)
                  (define (pos _) 0)
                  (define (same (Cons x x)) x)
                  (define (same _) 0)
                  (define (pair (Cons (Cons a b) rest)) (+ a b))
                  (define (pair _) 0)))
         (el (tl-emit-program forms)))
    (dolist (form el) (eval form t))
    (let ((cons (lambda (a b) (list 'Cons a b))))
      (should (equal (funcall 'len 'Nil) 0))
      (should (equal (funcall 'len (funcall cons 1 'Nil)) 1))
      (should (equal (funcall 'zero 0) 1))
      (should (equal (funcall 'zero 5) 0))
      (should (equal (funcall 'head (funcall cons 7 'Nil)) 7))
      (should (equal (funcall 'head 'Nil) 'Nil))
      (should (equal (funcall 'pos (funcall cons 3 'Nil)) 3))
      (should (equal (funcall 'pos (funcall cons -1 'Nil)) 0))
      (should (equal (funcall 'same (funcall cons 4 4)) 4))
      (should (equal (funcall 'same (funcall cons 4 5)) 0))
      (should (equal (funcall 'pair (funcall cons (funcall cons 2 3) 'Nil))
                     5))
      (should (equal (funcall 'pair 9) 0)))
    ;; A call that matches no clause reports the clause, not a Lisp error.
    (should-error (funcall 'pair 9 10) :type 'error)))

(ert-deftest tl-emit-pattern-lambda ()
  "A lambda with pattern parameters becomes a matching closure."
  (let* ((el (tl-emit-program
              '((datatype List (Nil) (Cons a b))
                (define first (lambda ((Cons x xs)) x))
                (define whole (lambda (x) x)))))
         (first (nth 0 el)))
    (eval first t)
    (eval (nth 1 el) t)
    (should (equal (funcall 'first (list 'Cons 1 'Nil)) 1))
    (should-error (funcall 'first 'Nil) :type 'error)))

(ert-deftest tl-emit-applied-parameter ()
  (let ((el (tl-emit-program '((define (twice f x) (f (f x)))))))
    (should (equal el '((defun twice (f x) (funcall f (funcall f x))))))
    (eval (car el) t)
    (should (equal (funcall 'twice (lambda (x) (+ x 1)) 5) 7))))

(ert-deftest tl-emit-prunes-dead-bindings ()
  "A binding nobody reads and whose initializer is pure disappears."
  (let ((el (tl-emit-program
             '((define (f n)
                 (Let ((dead 1) (live 2))
                   (+ live n)))))))
    (should (equal el '((defun f (n) (let* ((live 2)) (+ live n)))))))
  ;; A binding shadowed before any read is dead even if the shadowed
  ;; name is read later.
  (let ((el (tl-emit-program
             '((define (g n)
                 (Let ((x nil))
                   (Let ((x 3) (y nil))
                     (+ x n))))))))
    (should (equal el '((defun g (n) (let* ((x 3)) (+ x n))))))))

(ert-deftest tl-emit-prunes-dead-setq ()
  "A Setq whose target is not read again in the body disappears."
  (let ((el (tl-emit-program
             '((define (f n)
                 (Let ((x 0) (y 1))
                   (Seq (Setq x 2) (+ y n))))))))
    (should (equal el '((defun f (n) (let* ((y 1)) (+ y n)))))))
  ;; A loop body keeps its Setqs: the next iteration reads them.
  (let ((el (tl-emit-program
             '((define (g n)
                 (Let ((x 0))
                   (While (< x n) (Setq x (+ x 1)))
                   x))))))
    (should (string-match-p "(setq x" (format "%S" el)))))

(ert-deftest tl-emit-folds-constant-if ()
  (should (equal (tl-emit-program '((define (f x) (if True 1 2))))
                 '((defun f (x) 1))))
  (should (equal (tl-emit-program '((define (g x) (if False 1 2))))
                 '((defun g (x) 2))))
  (should (equal (tl-emit-program '((define (h x) (if t 1 2))))
                 '((defun h (x) 1))))
  ;; The same folding runs inside a loop body, where a constant branch
  ;; must disappear without weakening the loop's own liveness rule.
  (should (equal (tl-emit-program
                  '((define (k n)
                      (While (< n 10)
                        (if nil (error "no") (Setq n (+ n 1)))))))
                 '((defun k (n)
                    (while (< n 10) (setq n (+ n 1))))))))

(ert-deftest tl-emit-error-quotes-source-position ()
  "An emitter error names the definition's Aldor position."
  (let ((pos (make-hash-table :test #'eq)))
    (puthash 'f '("a.as" 1 2) pos)
    (let* ((err (should-error
                 (tl-emit-program '((define (f x) (lambda (y) 1 2))) pos)
                 :type 'termlisp-emit-error))
           (msg (error-message-string err)))
      (should (string-match-p "a\\.as:1:2" msg)))))

(ert-deftest tl-aldor-node-position-reads-non-id-children ()
  "A position inside an Apply or Lambda is found through its first Id.
Only Id nodes carry `srcpos'; the enclosing node derives its position
from the identifiers below it."
  (let ((apply-node '(Apply (Id (srcpos "a.as" 3 4) (name . f))
                            (LitInteger "1")))
        (lambda-node '(Lambda (Comma) (Id (name . T))
                              (Id (srcpos "a.as" 5 6) (name . x))
                              (Label x (LitInteger "1")))))
    (should (equal (tl-aldor--node-position apply-node) '("a.as" 3 4)))
    (should (equal (tl-aldor--node-position lambda-node) '("a.as" 5 6)))
    ;; An unsupported wrapper names the same position, not just its tag.
    (let* ((err (should-error
                 (tl-aldor-lower
                  (tl-abn-resolve
                   (list (list 'Bogus apply-node) (vector) (vector))))
                 :type 'termlisp-aldor-error))
           (msg (error-message-string err)))
      (should (string-match-p "Bogus" msg))
      (should (string-match-p "a\\.as:3:4" msg)))))

(ert-deftest tl-aldor-define-mangle-keys-by-position ()
  "Two definitions of one reserved name keep separate mangled targets.
The source position is the definition key; keying only by the name
would make the second clause overwrite the first."
  (let* ((tree (list
                'Sequence
                (list 'Define
                      (list 'Declare
                            (list 'Id '(srcpos "a.as" 1 1)
                                  (cons 'name '<<))
                            (list 'Id (cons 'name 'T)))
                      '(LitInteger "1"))
                (list 'Define
                      (list 'Declare
                            (list 'Id '(srcpos "a.as" 2 1)
                                  (cons 'name '<<))
                            (list 'Id (cons 'name 'T)))
                      '(LitInteger "2"))))
         (abn (tl-abn--make :tree tree :symes [] :sefos []))
         (first (nth 1 (nth 1 (nth 1 tree))))
         (second (nth 1 (nth 1 (nth 2 tree)))))
    (let ((tl-aldor--define-mangle nil))
      (tl-aldor--scan-defines abn tree)
      (should (= 2 (length tl-aldor--define-mangle)))
      (should (tl-aldor--mangled-def first))
      (should (tl-aldor--mangled-def second))
      (should-not (eq (tl-aldor--mangled-def first)
                      (tl-aldor--mangled-def second))))))


(ert-deftest tl-emit-default-constructors ()
  (should (equal (tl-emit-program
                  '((define none Nil)
                    (define (cons2 a b) (Cons a b))))
                 '((defconst none 'Nil)
                   (defun cons2 (a b) (list 'Cons a b))))))

;;; End to end: blocks with early exits and locals

(defun tl-test--compile-load (name source &optional library)
  "Compile Aldor SOURCE named NAME in a temp dir; load the result.
LIBRARY is passed to `tl-aldor-compile-file'; nil means fricas.
Return the generated source string."
  (let* ((dir (make-temp-file (format "tl-%s" name) t))
         (as-file (expand-file-name (concat name ".as") dir))
         (el-file (expand-file-name (concat name ".el") dir)))
    (unwind-protect
        (progn
          (with-temp-file as-file (insert source))
          (let ((generated (tl-aldor-compile-file as-file :output el-file
                                                  :library library)))
            (with-temp-buffer
              (insert-file-contents el-file)
              (condition-case nil
                  (while t (eval (read (current-buffer)) t))
                (end-of-file nil)))
            generated))
      (delete-directory dir t))))

(ert-deftest tl-aldor-e2e-block ()
  (skip-unless (tl-aldor-available-p))
  (let ((source
         (tl-test--compile-load
          "blk"
          (concat "#include \"fricas\"\n"
                  "import from Integer, Boolean;\n"
                  "\n"
                  "classify(n: Integer): Integer == {\n"
                  "  n > 10 => 2;\n"
                  "  n < 0 => -1;\n"
                  "  0\n"
                  "};\n"
                  "\n"
                  "acc(n: Integer): Integer == {\n"
                  "  local s: Integer := 0;\n"
                  "  s := s + n;\n"
                  "  s := s + n;\n"
                  "  s\n"
                  "};\n"))))
    (should (string-match-p "(defun classify " source))
    (should (equal (funcall 'classify 12) 2))
    (should (equal (funcall 'classify -3) -1))
    (should (equal (funcall 'classify 7) 0))
    (should (equal (funcall 'acc 5) 10))))

(ert-deftest tl-aldor-e2e-list ()
  (skip-unless (tl-aldor-available-p))
  (let ((source
         (tl-test--compile-load
          "lst"
          (concat "#include \"fricas\"\n"
                  "import from Integer, Boolean, List Integer;\n"
                  "\n"
                  "sumList(l: List Integer): Integer ==\n"
                  "  if empty? l then 0 else first l + sumList(rest l);\n"
                  "\n"
                  "mk(): List Integer == cons(1, cons(2, nil));\n"
                  "lit(): List Integer == [1, 2];\n"
                  "app(): Integer == twice((x: Integer): Integer +-> x + 1, 5);\n"
                  "twice(f: (Integer -> Integer), x: Integer): Integer == f(f x);\n"))))
    (should (string-match-p "(defun sumList " source))
    (should (equal (funcall 'sumList (funcall 'mk)) 3))
    (should (equal (funcall 'lit) (list 'Cons 1 (list 'Cons 2 'Nil))))
    (should (equal (funcall 'app) 7))))

;;; Records and unions

(ert-deftest tl-emit-record-union ()
  (let ((el (tl-emit-program
             '((define (mk a b) (Record a b))
               (define (fst r) (Field r 0))
               (define (setfst r v) (FieldSet r 0 v))
               (define (uin v) (Union 0 v))
               (define (ucase u) (UnionCase u 1))))))
    (should (equal el '((defun mk (a b) (vector a b))
                        (defun fst (r) (aref r 0))
                        (defun setfst (r v)
                          (let ((rec r))
                            (aset rec 0 v)
                            rec))
                        (defun uin (v) (vector 0 v))
                        (defun ucase (u) (eq (aref u 0) 1)))))))

(ert-deftest tl-aldor-e2e-record ()
  (skip-unless (tl-aldor-available-p))
  (let ((source
         (tl-test--compile-load
          "rec"
          (concat "#include \"fricas\"\n"
                  "import from Integer, Boolean;\n"
                  "\n"
                  "testA(): Integer == {\n"
                  "  local r: Record(a: Integer, b: Boolean) := [7, true];\n"
                  "  r.a\n"
                  "};\n"
                  "\n"
                  "testB(): Boolean == {\n"
                  "  local r: Record(a: Integer, b: Boolean) := [7, true];\n"
                  "  r.b\n"
                  "};\n"
                  "\n"
                  "testC(): Integer == {\n"
                  "  local r: Record(a: Integer, b: Boolean) := [7, true];\n"
                  "  r.a := 9;\n"
                  "  r.a\n"
                  "};\n"))))
    (should (string-match-p "(defun testA " source))
    (should (equal (funcall 'testA) 7))
    (should (equal (funcall 'testB) t))
    (should (equal (funcall 'testC) 9))))

(ert-deftest tl-aldor-e2e-union ()
  (skip-unless (tl-aldor-available-p))
  (let ((source
         (tl-test--compile-load
          "uni"
          (concat "#include \"fricas\"\n"
                  "import from Integer, Boolean;\n"
                  "\n"
                  "testD(): Boolean == {\n"
                  "  local u: Union(i: Integer, b: Boolean) := [3];\n"
                  "  u case i\n"
                  "};\n"
                  "\n"
                  "testE(): Integer == {\n"
                  "  local u: Union(i: Integer, b: Boolean) := [3];\n"
                  "  u.i\n"
                  "};\n"
                  "\n"
                  "testF(): Boolean == {\n"
                  "  local u: Union(i: Integer, b: Boolean) := [true];\n"
                  "  u case b\n"
                  "};\n"))))
    (should (string-match-p "(defun testD " source))
    (should (eq (funcall 'testD) t))
    (should (equal (funcall 'testE) 3))
    (should (eq (funcall 'testF) t))))

(ert-deftest tl-aldor-e2e-union-branch ()
  "union v picks the branch from the payload's static type, even
when the payload is an untyped literal."
  (skip-unless (tl-aldor-available-p))
  (let ((source
         (tl-test--compile-load
          "unb"
          (concat "#include \"fricas\"\n"
                  "import from Integer, Boolean;\n"
                  "\n"
                  "uA(): Boolean == {\n"
                  "  local u: Union(i: Integer, b: Boolean) := union 3;\n"
                  "  u case i\n"
                  "};\n"
                  "\n"
                  "uB(): Integer == {\n"
                  "  local u: Union(i: Integer, b: Boolean) := union 3;\n"
                  "  u.i\n"
                  "};\n"))))
    (should (string-match-p "(defun uA " source))
    (should (eq (funcall 'uA) t))
    (should (equal (funcall 'uB) 3))))

(ert-deftest tl-aldor-e2e-generate ()
  "generate/yield, for-in over a Generator, tuple assignment, bare
local declarations, and a program-defined `cons' shadowing the
builtin operator mapping."
  (skip-unless (tl-aldor-available-p))
  (let ((cons-cell (and (fboundp 'cons) (symbol-function 'cons)))
        (gen-src nil)
        (main-val nil))
    (unwind-protect
        (progn
          (setq gen-src
                (tl-test--compile-load
                 "genT"
                 (concat "#include \"fricas\"\n"
                         "import from Integer, Boolean;\n"
                         "\n"
                         "genSum(): Integer == {\n"
                         "  s: Integer := 0;\n"
                         "  g: Generator Integer := generate { yield 1; yield 2; yield 3 };\n"
                         "  for x in g repeat s := s + x;\n"
                         "  s\n"
                         "};\n"
                         "\n"
                         "tup(): Integer == {\n"
                         "  local a: Integer := 0;\n"
                         "  local b: Integer := 0;\n"
                         "  (a, b) := (10, 32);\n"
                         "  a + b\n"
                         "};\n"
                         "\n"
                         "cons(a: Integer, b: Integer): Integer == a * 100 + b;\n"
                         "shadow(): Integer == cons(3, 4);\n"
                         "\n"
                         "main(): Integer == genSum() + tup() + shadow();\n")))
          ;; The program defines `cons', shadowing the elisp builtin;
          ;; main needs it, but the rest of the session needs the real
          ;; one back afterwards.
          (setq main-val (funcall 'main)))
      (if cons-cell (fset 'cons cons-cell) (fmakunbound 'cons)))
    (should (string-match-p "(defun genSum " gen-src))
    (should (string-match-p "(defun cons " gen-src))
    ;; A Generator is a resumable closure pulled one element at a time.
    (should (string-match-p "funcall %gen" gen-src))
    (should (string-match-p "tl-gen-yield" gen-src))
    ;; 1+2+3 from the generator, 10+32 from the tuple assignment,
    ;; 3*100+4 from the program's own cons.
    (should (equal main-val 352))))

;;; End to end: domains, categories and extend

(ert-deftest tl-aldor-e2e-domains-do-not-collide ()
  "Two domains exporting `double' keep separate instances."
  (skip-unless (tl-aldor-available-p))
  (let ((source
         (tl-test--compile-load
          "dom2"
          (concat "#include \"fricas\"\n"
                  "import from Integer, Boolean;\n"
                  "\n"
                  "A: with { double: Integer -> Integer } ==\n"
                  "  add { double(x: Integer): Integer == x + x }\n"
                  "B: with { double: Integer -> Integer } ==\n"
                  "  add { double(x: Integer): Integer == x * x }\n"
                  "\n"
                  "domF(n: Integer): Integer == { import from A; double n }\n"
                  "domG(n: Integer): Integer == { import from B; double n }\n"))))
    (should (string-match-p "double\\$a" source))
    (should (string-match-p "double\\$b" source))
    (should (equal (funcall 'domF 5) 10))
    (should (equal (funcall 'domG 5) 25))))

(ert-deftest tl-aldor-e2e-parameterized-domain-monomorphized ()
  "A parameterized domain is instantiated once per argument domain."
  (skip-unless (tl-aldor-available-p))
  (let ((source
         (tl-test--compile-load
          "param2"
          (concat "#include \"fricas\"\n"
                  "import from Integer, Boolean;\n"
                  "\n"
                  "define CatX: Category == with {\n"
                  "  val: % -> Integer;\n"
                  "  mk: Integer -> %\n"
                  "}\n"
                  "A: CatX == add {\n"
                  "  Rep ==> Integer;\n"
                  "  val(x: %): Integer == x pretend Integer;\n"
                  "  mk(n: Integer): % == n pretend %\n"
                  "}\n"
                  "B: CatX == add {\n"
                  "  Rep ==> Integer;\n"
                  "  val(x: %): Integer == (2 * (x pretend Integer)) pretend Integer;\n"
                  "  mk(n: Integer): % == n pretend %\n"
                  "}\n"
                  "Wrap(T: CatX): with { twice: Integer -> Integer } == add {\n"
                  "  twice(n: Integer): Integer == { import from T; val (mk n) + val (mk n) }\n"
                  "}\n"
                  "\n"
                  "paramF(n: Integer): Integer == { import from Wrap(A); twice n }\n"
                  "paramG(n: Integer): Integer == { import from Wrap(B); twice n }\n"))))
    (should (string-match-p "twice\\$Wrap\\$a" source))
    (should (string-match-p "twice\\$Wrap\\$b" source))
    (should (equal (funcall 'paramF 3) 6))
    (should (equal (funcall 'paramG 3) 12))))

(ert-deftest tl-aldor-e2e-category-default ()
  "A category `default' body fills an operation the domain omits."
  (skip-unless (tl-aldor-available-p))
  (let ((source
         (tl-test--compile-load
          "catdef"
          (concat "#include \"fricas\"\n"
                  "import from Integer, Boolean;\n"
                  "\n"
                  "define MyCat: Category == with {\n"
                  "  foo: % -> Integer;\n"
                  "  bar: % -> Integer;\n"
                  "  default { bar(x: %): Integer == foo x + 1 }\n"
                  "}\n"
                  "D: MyCat == add { Rep ==> Integer; foo(x: %): Integer == 1 }\n"
                  "\n"
                  "catF(n: Integer): Integer == { import from D; bar(n pretend D) }\n"))))
    (should (string-match-p "bar\\$d" source))
    (should (equal (funcall 'catF 5) 2))))

(ert-deftest tl-aldor-e2e-extend-merges-operations ()
  "`extend D' contributes callable operations to D."
  (skip-unless (tl-aldor-available-p))
  (let ((source
         (tl-test--compile-load
          "extuser"
          (concat "#include \"fricas\"\n"
                  "import from Integer, Boolean;\n"
                  "\n"
                  "D: with { foo: Integer -> Integer } == add { foo(x: Integer): Integer == x + 1 }\n"
                  "extend D: with { bar: Integer -> Integer } == add { bar(x: Integer): Integer == foo x + 1 }\n"
                  "import from D;\n"
                  "\n"
                  "extF(n: Integer): Integer == bar n;\n"))))
    (should (string-match-p "bar\\$d" source))
    (should (equal (funcall 'extF 4) 6))))

(ert-deftest tl-aldor-e2e-has-decided-statically ()
  "`D has C' is decided from the category chain, true and false."
  (skip-unless (tl-aldor-available-p))
  (let ((source
         (tl-test--compile-load
          "hass"
          (concat "#include \"fricas\"\n"
                  "import from Integer, Boolean;\n"
                  "\n"
                  "define C1: Category == with { foo: % -> Integer }\n"
                  "define C2: Category == with { bar: % -> Integer }\n"
                  "D: C1 == add { Rep ==> Integer; foo(x: %): Integer == 1 }\n"
                  "\n"
                  "hasC1(n: Integer): Integer == { if D has C1 then n else 0 }\n"
                  "hasC2(n: Integer): Integer == { if D has C2 then n else 0 }\n"))))
    (should (equal (funcall 'hasC1 7) 7))
    (should (equal (funcall 'hasC2 7) 0))))

(ert-deftest tl-aldor-e2e-qualified-call ()
  "A `(op arg)$Domain' call reaches that domain's instance."
  (skip-unless (tl-aldor-available-p))
  (let ((source
         (tl-test--compile-load
          "qual"
          (concat "#include \"fricas\"\n"
                  "import from Integer, Boolean;\n"
                  "\n"
                  "D: with { foo: Integer -> Integer } ==\n"
                  "  add { foo(x: Integer): Integer == x + 1 }\n"
                  "\n"
                  "qualF(n: Integer): Integer == (foo n)$D;\n"))))
    (should (string-match-p "foo\\$d" source))
    (should (equal (funcall 'qualF 4) 5))))

;;; Loops

(ert-deftest tl-emit-loop-forms ()
  (let ((el (tl-emit-program
             '((define (sumto n)
                 (Let ((i 1) (acc 0))
                   (While (<= i n)
                     (Setq acc (+ acc i))
                     (Setq i (+ i 1)))
                   acc))
               (define (stop x)
                 (Catch tl-loop-break
                   (While True
                     (Seq (if x (Break) nil) 1))))
               (define (adv x)
                 (Catch tl-loop-next
                   (While True
                     (Seq (if x (Iterate) nil) (Setq x nil)))))))))
    (should (equal el '((defun sumto (n)
                          (let* ((i 1) (acc 0))
                            (while (<= i n)
                              (setq acc (+ acc i))
                              (setq i (+ i 1)))
                            acc))
                        (defun stop (x)
                          (catch 'tl-loop-break
                            (while t
                              (progn (if x (throw 'tl-loop-break nil) nil)
                                     1))))
                        (defun adv (x)
                          (catch 'tl-loop-next
                            (while t
                              (progn (if x (throw 'tl-loop-next nil) nil)
                                     (setq x nil))))))))
    (eval (nth 0 el) t)
    (eval (nth 1 el) t)
    (eval (nth 2 el) t)
    (should (equal (funcall 'sumto 5) 15))
    (should (equal (funcall 'sumto 10) 55))
    (should (null (funcall 'stop t)))
    (should (null (funcall 'adv t)))))

(ert-deftest tl-emit-tail-call ()
  (let ((el (tl-emit-program
             '((define (tcosum n acc)
                 (if (< n 1) acc (tcosum (- n 1) (+ acc n))))
               (define (tcofib n)
                 (if (< n 2) n (+ (tcofib (- n 1)) (tcofib (- n 2)))))))))
    (should (equal (nth 3 (nth 0 el))
                   '(let ((tl-tco-args (vector n acc)) (tl-tco-ret nil))
                      (while tl-tco-args
                        (setq tl-tco-ret
                              (let ((n (aref tl-tco-args 0))
                                    (acc (aref tl-tco-args 1)))
                                (setq tl-tco-args nil)
                                (if (< n 1)
                                    acc
                                  (setq tl-tco-args
                                        (vector (- n 1) (+ acc n)))))))
                      tl-tco-ret)))
    ;; No tail self call: emitted unchanged.
    (should (equal (nth 3 (nth 1 el))
                   '(if (< n 2) n (+ (tcofib (- n 1)) (tcofib (- n 2))))))
    (eval (nth 0 el) t)
    (eval (nth 1 el) t)
    (should (equal (funcall 'tcosum 10 0) 55))
    (should (equal (funcall 'tcofib 10) 55))
    ;; Constant stack: 100000 tail iterations succeed.
    (should (equal (funcall 'tcosum 100000 0) 5000050000))))

(ert-deftest tl-aldor-lower-break-outside-loop-error ()
  (let* ((triple (list '(|Define|
                          (|Declare| (|Id| (|syme| |ref| . 0))
                                     (|Id| (|syme| |ref| . 1)))
                          (|Lambda|
                           (|Comma|)
                           (|Id| (|syme| |ref| . 1))
                           (|Sequence|
                            (|Break| nil)
                            (|LitInteger| "1"))))
                       (vector '((|name| . |f|) (|type| |ref| . 0))
                               '((|name| . |Integer|)))
                       (vector '(|Id| (|state| . "tposs") (|name| . |Integer|))))))
    (should-error (tl-aldor-lower (tl-abn-resolve triple))
                  :type 'termlisp-aldor-error)))

;;; Independent IR verification

(defun tl-test--verify-error (forms positions)
  "Return the message of the verify error FORMS raises."
  (condition-case err
      (progn (tl-verify-program forms positions)
             nil)
    (termlisp-verify-error (error-message-string err))))

(ert-deftest tl-verify-undefined-call ()
  "An undefined callee is reported with its definition's position."
  (let* ((pos (make-hash-table :test #'eq))
         (forms '((define (f x) (nope x))))
         (msg (progn (puthash 'f '("a.as" 3 7) pos)
                     (tl-test--verify-error forms pos))))
    (should msg)
    (should (string-match-p "a\\.as:3:7" msg))
    (should (string-match-p "undefined function nope" msg))))

(ert-deftest tl-verify-arity-mismatch ()
  (let* ((pos (make-hash-table :test #'eq))
         (forms '((define (f x y) x)
                  (define (g z) (f z))))
         (msg (progn (puthash 'g '("a.as" 9 1) pos)
                     (tl-test--verify-error forms pos))))
    (should msg)
    (should (string-match-p "a\\.as:9:1" msg))
    (should (string-match-p "wrong number of arguments to f" msg))))

(ert-deftest tl-verify-setq-unbound ()
  (let* ((pos (make-hash-table :test #'eq))
         (forms '((define (f x) (Seq (Setq y 1) y))))
         (msg (progn (puthash 'f '("a.as" 2 2) pos)
                     (tl-test--verify-error forms pos))))
    (should msg)
    (should (string-match-p "Setq of unbound variable y" msg))))

(ert-deftest tl-verify-constructor-arity ()
  (let* ((pos (make-hash-table :test #'eq))
         (forms '((datatype Pair (Mk a b))
                  (define (f x) (Mk x))))
         (msg (progn (puthash 'f '("a.as" 5 4) pos)
                     (tl-test--verify-error forms pos))))
    (should msg)
    (should (string-match-p "constructor Mk expects 2 fields, got 1" msg))))

(ert-deftest tl-verify-break-outside-loop ()
  (let* ((pos (make-hash-table :test #'eq))
         (forms '((define (f x) (Break))))
         (msg (progn (puthash 'f '("a.as" 4 3) pos)
                     (tl-test--verify-error forms pos))))
    (should msg)
    (should (string-match-p "Break outside a loop" msg))
    (should (string-match-p "a\\.as:4:3" msg))))

(ert-deftest tl-verify-accepts-valid-ir ()
  "A recursive loop with a local call verifies unchanged."
  (let* ((forms
          '((datatype List (Nil) (Cons a b))
            (define (len xs)
              (if (eq xs 'Nil) 0 (+ 1 (len (rest xs)))))
            (define (sum n)
              (Let ((i 0) (acc 0))
                (While (< i n)
                  (Setq acc (+ acc i))
                  (Setq i (+ i 1))
                  (if (eq i n) (Break) nil))
                acc))
            (define (call f x) (f x))
            (define (main n) (sum n))))
         (pos (make-hash-table :test #'eq)))
    (dolist (name '(len sum call main))
      (puthash name '("a.as" 1 1) pos))
    (should (eq (tl-verify-program forms pos) forms))))

;;; Remaining ABN nodes

(defun tl-test--lower-tree (tree)
  "Lower a bare ABN TREE with empty syme and sefo tables."
  (tl-aldor-lower (tl-abn-resolve (list tree (vector) (vector)))))

(ert-deftest tl-aldor-lower-transparent-nodes ()
  "Wrappers lower to their child's value."
  (dolist (tree '((|Paren| (|LitInteger| "7"))
                  (|Do| (|LitInteger| "7"))
                  (|Documented| (|LitInteger| "7") (|LitString| "doc"))
                  (|Hide| (|LitInteger| "7"))
                  (|Fix| (|LitInteger| "7"))
                  (|Builtin| (|LitInteger| "7"))
                  (|Default| (|LitInteger| "7"))
                  (|Free| (|LitInteger| "7"))
                  (|Fluid| (|LitInteger| "7"))
                  (|DDefine| (|LitInteger| "7"))))
    (should (equal (tl-test--lower-tree tree) '(7)))))

(ert-deftest tl-aldor-lower-unit-and-macro-defines ()
  (should (equal (tl-test--lower-tree '(|Unit|)) '(nil)))
  (should (equal (tl-test--lower-tree '(|MDefine| (|LitInteger| "1")
                                                 (|LitInteger| "2")))
                 '(nil))))

(ert-deftest tl-aldor-lower-refuses-unknown-node-by-name ()
  "An unrepresentable node is refused by name with its position."
  (let* ((tree '(|Bogus| (|srcpos| "a.as" 2 3)
                        (|LitInteger| "1")))
         (err (should-error (tl-test--lower-tree tree)
                            :type 'termlisp-aldor-error))
         (msg (error-message-string err)))
    (should (string-match-p "Bogus" msg))
    (should (string-match-p "a\\.as:2:3" msg))))

(defun tl-test--eval-tree (tree)
  "Lower, emit, and evaluate a bare ABN TREE, returning its value."
  (eval (car (tl-emit-program (tl-test--lower-tree tree))) t))

(ert-deftest tl-aldor-lower-nothing-and-never ()
  ;; `aldor -Fabn' prints `()' for Nothing and treats it as an empty
  ;; top-level statement, so it emits no form.
  (should (equal (tl-test--lower-tree '(|Nothing|)) nil))
  (should (equal (tl-test--lower-tree '(|Never|)) '((error "never"))))
  (should-error (tl-test--eval-tree '(|Never|)) :type 'error))

(ert-deftest tl-aldor-lower-select ()
  "Select evaluates its test once and takes the first matching case."
  (let ((tree '( |Select| (|LitInteger| "2")
                 (|Sequence|
                  (|Exit| (|Test| (|LitInteger| "1")) (|LitInteger| "10"))
                  (|Exit| (|Test| (|LitInteger| "2")) (|LitInteger| "20"))
                  (|LitInteger| "30")))))
    (should (equal (tl-test--eval-tree tree) 20))
    (should (equal (tl-test--eval-tree
                    '( |Select| (|LitInteger| "9")
                       (|Sequence|
                        (|Exit| (|Test| (|LitInteger| "1"))
                                (|LitInteger| "10"))
                        (|LitInteger| "30"))))
                   30))
    ;; String constants compare by content, not identity.
    (should (equal (tl-test--eval-tree
                    '( |Select| (|LitString| "b")
                       (|Sequence|
                        (|Exit| (|Test| (|LitString| "a"))
                                (|LitInteger| "1"))
                        (|Exit| (|Test| (|LitString| "b"))
                                (|LitInteger| "2"))
                        (|LitInteger| "3"))))
                   2))))

(ert-deftest tl-aldor-lower-try-raise ()
  "A raised domain is matched by the except clause's `Has' test."
  (let ((tree '( |Try|
                 (|Raise| (|Id| (|name| . |Boom|)))
                 (|Id| (|name| . |E|))
                 (|Sequence|
                  (|Exit|
                   (|Test| (|Has| (|Id| (|name| . |E|))
                                  (|Id| (|name| . |Boom|))))
                   (|LitInteger| "7"))
                  (|LitInteger| "9"))
                 nil)))
    (should (equal (tl-test--eval-tree tree) 7))
    ;; A parameterized exception domain raises under its head name.
    (should
     (equal
      (tl-test--eval-tree
       '( |Try|
          (|Raise| (|Apply| (|Id| (|name| . |Boom|))
                            (|LitInteger| "1")))
          (|Id| (|name| . |E|))
          (|Sequence|
           (|Exit| (|Test| (|Has| (|Id| (|name| . |E|))
                                  (|Apply| (|Id| (|name| . |Boom|))
                                           (|LitInteger| "1"))))
                   (|LitInteger| "8"))
           (|LitInteger| "9"))
          nil))
      8)))
  ;; No matching handler: the exception propagates.
  (should-error
   (tl-test--eval-tree
    '( |Try|
       (|Raise| (|Id| (|name| . |Boom|)))
       (|Id| (|name| . |E|))
       (|Sequence|
        (|Exit| (|Test| (|Has| (|Id| (|name| . |E|))
                               (|Id| (|name| . |Other|))))
                (|LitInteger| "1")))
       nil))
   :type 'error))

(ert-deftest tl-aldor-lower-try-finally ()
  "A finally clause is emitted as unwind-protect around the handler."
  (let* ((tree '( |Try| (|LitInteger| "1")
                  (|Id| (|name| . |E|)) nil (|LitInteger| "2")))
         (ir (car (tl-test--lower-tree tree)))
         (el (car (tl-emit-program (list ir)))))
    (should (equal (car ir) 'UnwindProtect))
    (should (equal (car el) 'unwind-protect))
    (should (equal (eval el t) 1))))

(ert-deftest tl-aldor-lower-except-and-quote ()
  "A type-level except keeps its underlying type; Quote still refuses."
  (should (equal (tl-test--lower-tree
                  '(|Except| (|LitInteger| "7")
                             (|Id| (|name| . |Boom|))))
                 '(7)))
  (should-error (tl-test--lower-tree '(|Quote| (|LitInteger| "7")))
                :type 'termlisp-aldor-error))

(ert-deftest tl-aldor-lower-delay ()
  "Delay builds a memoized thunk; Force consumes it."
  (let* ((tree '(|Delay| (|LitInteger| "42")))
         (ir (car (tl-test--lower-tree tree)))
         (el (car (tl-emit-program (list ir))))
         (thunk (eval el t)))
    (should (eq (car ir) 'Delay))
    (should (functionp thunk))
    (should (equal (funcall thunk) 42))
    (should (equal (funcall thunk) 42))))

(ert-deftest tl-aldor-e2e-loop ()
  "Segment and list iterators, while, repeat, break, mutation."
  (skip-unless (tl-aldor-available-p))
  (let* ((dir (make-temp-file "tl-aldor-loop" t))
         (as-file (expand-file-name "loop.as" dir))
         (el-file (expand-file-name "loop.el" dir)))
    (unwind-protect
        (progn
          (with-temp-file as-file
            (insert "#include \"fricas\"\n"
                    "import from Integer, Boolean, List Integer;\n"
                    "\n"
                    "sumSeg(n: Integer): Integer == {\n"
                    "  local s: Integer := 0;\n"
                    "  for i in 1..n repeat s := s + i;\n"
                    "  s\n"
                    "};\n"
                    "\n"
                    "sumDown(n: Integer): Integer == {\n"
                    "  local s: Integer := 0;\n"
                    "  for i in n..1 by -1 repeat s := s + i;\n"
                    "  s\n"
                    "};\n"
                    "\n"
                    "sumL(l: List Integer): Integer == {\n"
                    "  local s: Integer := 0;\n"
                    "  for x in l repeat s := s + x;\n"
                    "  s\n"
                    "};\n"
                    "\n"
                    "cd(n: Integer): Integer == {\n"
                    "  local k: Integer := n;\n"
                    "  local c: Integer := 0;\n"
                    "  while k > 0 repeat {\n"
                    "    c := c + k;\n"
                    "    k := k - 1;\n"
                    "  };\n"
                    "  c\n"
                    "};\n"
                    "\n"
                    "brk(n: Integer): Integer == {\n"
                    "  local k: Integer := 0;\n"
                    "  local c: Integer := 0;\n"
                    "  repeat {\n"
                    "    k := k + 1;\n"
                    "    if k > n then break;\n"
                    "    c := c + k;\n"
                    "  };\n"
                    "  c\n"
                    "};\n"))
          (let ((source (tl-aldor-compile-file as-file :output el-file)))
            ;; A6: every top-level form carries its source position,
            ;; and the pruned loops leave no unused lexical bindings.
            (should (string-match-p ";;; [^:\n]+:[0-9]+:[0-9]+" source))
            (should-not (string-match-p "(s nil)" source))
            (let ((byte-compile-error-on-warn t))
              (byte-compile-file el-file)))
          (should (file-exists-p (concat el-file "c")))
          (load (concat el-file "c") nil t)
          (should (equal (funcall 'sumSeg 10) 55))
          (should (equal (funcall 'sumSeg 0) 0))
          (should (equal (funcall 'sumDown 5) 15))
          (should (equal (funcall 'sumL '(Cons 1 (Cons 2 (Cons 3 Nil)))) 6))
          (should (equal (funcall 'cd 5) 15))
          (should (equal (funcall 'brk 10) 55))
          (should (equal (funcall 'brk 0) 0)))
      (delete-directory dir t))))

(ert-deftest tl-aldor-e2e-iterate ()
  "Break/iterate with catch tags, and `|' generator filters."
  (skip-unless (tl-aldor-available-p))
  (let ((source
         (tl-test--compile-load
          "it"
          (concat "#include \"fricas\"\n"
                  "import from Integer, Boolean;\n"
                  "\n"
                  "it(n: Integer): Integer == {\n"
                  "  local k: Integer := 0;\n"
                  "  local c: Integer := 0;\n"
                  "  repeat {\n"
                  "    k := k + 1;\n"
                  "    if k > n then break;\n"
                  "    if even? k then iterate;\n"
                  "    c := c + k;\n"
                  "  };\n"
                  "  c\n"
                  "};\n"
                  "\n"
                  "filt(n: Integer): Integer == {\n"
                  "  local s: Integer := 0;\n"
                  "  for i in 1..n | even? i repeat s := s + i;\n"
                  "  s\n"
                  "};\n"
                  "\n"
                  "filtLe(n: Integer): Integer == {\n"
                  "  local s: Integer := 0;\n"
                  "  for i in 1..n | i <= 3 repeat s := s + i;\n"
                  "  s\n"
                  "};\n"))))
    (should (string-match-p "(defun it " source))
    (should (equal (funcall 'it 5) 9))
    (should (equal (funcall 'it 1) 1))
    (should (equal (funcall 'filt 10) 30))
    (should (equal (funcall 'filtLe 10) 6))))

;;; Typing the lowering IR

(ert-deftest tl-ir-typecheck-defines ()
  "The HM inferencer types emitted IR forms (not just termlisp source)."
  (let* ((env (tl-typecheck-ir
               '((define (f x) (+ x 1))
                 (define (g n)
                   (Let ((i 1) (acc 0))
                     (While (<= i n)
                       (Setq acc (+ acc i))
                       (Setq i (+ i 1)))
                     acc)))))
         (sc (gethash 'f (tl-env-type-env env))))
    (should (equal (tl-tscheme-type sc) (tl-tarrow (tl-tint) (tl-tint))))
    (should (equal (tl-tscheme-type (gethash 'g (tl-env-type-env env)))
                   (tl-tarrow (tl-tint) (tl-tint))))))

(ert-deftest tl-ir-typecheck-data-forms ()
  "Records, arrays and lists in the IR get structural types."
  (cl-flet ((result (ty)
              (while (and (tl-tcon-p ty) (eq (tl-tcon-name ty) '->))
                (setq ty (nth 1 (tl-tcon-args ty))))
              ty))
    (let ((env (tl-typecheck-ir
                '((define (mk a b) (Record a b))
                  (define (init n) (NewArray n 0))
                  (define (hd l) (ListFirst l))))))
      (should (eq (tl-tcon-name
                   (result (tl-tscheme-type (gethash 'mk (tl-env-type-env env)))))
                  'Record))
      (should (eq (tl-tcon-name
                   (result (tl-tscheme-type
                            (gethash 'init (tl-env-type-env env)))))
                  'Array))
      (should (eq (tl-tcon-name
                   (tl-tscheme-type (gethash 'hd (tl-env-type-env env))))
                  '->)))))

(ert-deftest tl-ir-handle-types ()
  "The oracle classifies handle/reference types apart from values."
  (should (tl-ir-handle-type-p (tl-tcon 'File nil)))
  (should (tl-ir-handle-type-p (tl-tcon 'TextReader nil)))
  (should (tl-ir-handle-type-p (tl-tcon 'Array (list (tl-tint)))))
  (should (tl-ir-handle-type-p (tl-tcon 'SomeDomain nil)))
  (should-not (tl-ir-handle-type-p (tl-tint)))
  (should-not (tl-ir-handle-type-p (tl-tcon 'List (list (tl-tint)))))
  (should-not (tl-ir-handle-type-p (tl-tstring))))

(ert-deftest tl-io-store-handles ()
  "Files are store handles; operations resolve them by id."
  (let* ((path (make-temp-file "termlisp-io-"))
         (id (tl-open path 'fileWrite)))
    (should (integerp id))
    (tl-write! ?a id)
    (tl-write! ?b id)
    (tl-close! id)
    (let ((rid (tl-open path 'fileRead)))
      (should (equal (tl-read! rid) ?a))
      (should (equal (tl-read! rid) ?b))
      (should (equal (tl-read! rid) tl-eof)))
    (delete-file path)))

;;; Graph unification

(ert-deftest tl-graph-unify-basic ()
  "Unifying two List applications links their element variables."
  (let* ((a (tl-make-var-node 'a))
         (b (tl-make-var-node 'b))
         (l1 (tl-make-node 'List (list a) t))
         (l2 (tl-make-node 'List (list b) t)))
    (should (tl-gnode-unify l1 l2))
    (should (eq (tl-gnode-deref a) (tl-gnode-deref b)))))

(ert-deftest tl-graph-unify-mismatch-rolls-back ()
  "A structural mismatch fails and leaves no bindings behind."
  (let* ((a (tl-make-var-node 'a))
         (b (tl-make-var-node 'b))
         (f (tl-make-node 'F (list a) t))
         (g (tl-make-node 'G (list b) t)))
    (should-not (tl-gnode-unify f g))
    (should (null (tl-node-bind a)))
    (should (null (tl-node-bind b)))))

(ert-deftest tl-graph-unify-occurs ()
  "The occurs check is optional; the default is equirecursive."
  (let* ((a (tl-make-var-node 'a))
         (l (tl-make-node 'List (list a) t)))
    (should-not (tl-gnode-unify a l t))
    (should (null (tl-node-bind a)))
    (should (tl-gnode-unify a l))))       ; cyclic/recursive allowed

(ert-deftest tl-graph-unify-shares ()
  "Unioning variables shares the whole structural class."
  (let* ((a (tl-make-var-node 'a))
         (b (tl-make-var-node 'b))
         (c (tl-make-var-node 'c)))
    (should (tl-gnode-unify a b))
    (should (tl-gnode-unify b c))
    (should (eq (tl-gnode-deref a) (tl-gnode-deref c)))))

(ert-deftest tl-unify-types-infinite ()
  "With the occurs check on, a cyclic unify reports an infinite type."
  (let* ((a (tl-fresh-tvar))
         (l (tl-tcon 'List (list a)))
         (tl-occurrence-check t))
    (should-error (tl-unify-types a l nil) :type 'termlisp-type-error)
    ;; The default remains equirecursive (no signal, cycle allowed).
    (let ((tl-occurrence-check nil))
      (should (car (tl-unify-types a l nil)))))
  ;; `tl-type-to-datum' renders a cycle with a finite back-reference.
  (let* ((a (tl-fresh-tvar))
         (l (tl-tcon 'List (list a))))
    (tl-unify-types a l nil)
    (should (string-match-p "!" (format "%S" (tl-type-to-datum l))))))

(ert-deftest tl-instantiate-scheme-yields-fresh-variables ()
  "Instantiating a scheme yields fresh variables each time.
This is the property `tl-fresh-instance-var' provides: a quantified
variable is copied, never shared, so one binding may be read at as many
types as it is used at.  It used to be asserted through
`tl-instantiate'; it is asserted through the production entry
point now, which is where the copying actually happens."
  (let* ((a (tl-fresh-tvar))
         (ty (tl-tcon 'List (list a)))
         (scheme (tl-tscheme (tl-free-tvars ty) ty)))
    (let ((i1 (tl-instantiate scheme))
          (i2 (tl-instantiate scheme)))
      (should-not (eq (car (tl-node-children i1))
                      (car (tl-node-children i2))))
      (should-not (eq (tl-gnode-deref (car (tl-node-children i1))) a)))))

;;; Unification-driven overload resolution

(ert-deftest tl-resolve-overload ()
  "The overload whose parameter unifies with the operand type wins."
  (let* ((list-int (tl-tcon 'List (list (tl-tint))))
         (prog (tl-tscheme nil (tl-tarrow (tl-tcon '% nil) (tl-tbool))))
         (lst (let ((a (tl-fresh-tvar)))
                (tl-tscheme (list a)
                            (tl-tarrow (tl-tcon 'List (list a))
                                       (tl-tbool)))))
         (cands (list (cons 'prog prog) (cons 'list lst))))
    ;; A List operand matches the list method, not the domain method.
    (should (eq (tl-resolve-overload list-int cands) 'list))
    ;; A domain value matches the program's method.
    (should (eq (tl-resolve-overload (tl-tcon '% nil) cands) 'prog))
    ;; An unrelated operand matches neither.
    (should-not (tl-resolve-overload (tl-tint) cands))))

;;; Graph-native instance resolution / entailment

(ert-deftest tl-entail-instances ()
  "Instances are matched by one-way graph matching, with entailed context."
  (let ((env (termlisp-make-env)))
    (tl-register-class env '(class Eq (a) nil))
    (tl-register-instance env '(instance (Eq Int) EqIntDict))
    (should (tl-entail-by-inst env (tl-constraint 'Eq (tl-tint))))
    (should-not (tl-entail-by-inst env (tl-constraint 'Eq (tl-tstring))))
    ;; Eq a => Eq (List a): the context is entailed recursively.
    (let ((a (tl-fresh-tvar)))
      (puthash 'Eq
               (cons (tl-instance 'Eq (tl-tcon 'List (list a))
                                  (list (tl-constraint 'Eq a)) nil nil)
                     (gethash 'Eq (tl-env-instance-env env)))
               (tl-env-instance-env env))
      (should (tl-entail-by-inst
               env (tl-constraint 'Eq (tl-tcon 'List (list (tl-tint))))))
      (should-not (tl-entail-by-inst
                   env (tl-constraint 'Eq (tl-tcon 'List (list (tl-tstring)))))))))

(ert-deftest tl-entail-superclass ()
  "A predicate is entailed by a superclass of one already held."
  (let ((env (termlisp-make-env)))
    (tl-register-class env '(class Eq (a) nil))
    (tl-register-class env '(class Ord (a) ((Eq (a)))))
    (should (tl-entail env (list (tl-constraint 'Ord (tl-tint)))
                       (tl-constraint 'Eq (tl-tint))))
    (should-not (tl-entail env (list (tl-constraint 'Ord (tl-tint)))
                           (tl-constraint 'Eq (tl-tstring))))))

(ert-deftest tl-context-reduction ()
  "split-context, ambiguity detection and defaulting."
  (let ((a (tl-fresh-tvar)) (b (tl-fresh-tvar)))
    ;; A predicate mentioning a generalized variable is retained; a
    ;; ground one is deferred.
    (let ((sp (tl-split-context
               nil (list a)
               (list (tl-constraint 'Eq (tl-tcon 'List (list a)))
                     (tl-constraint 'Eq (tl-tint))))))
      (should (= 1 (length (car sp))))
      (should (= 1 (length (cadr sp)))))
    ;; An ambiguous Num predicate defaults its variable to Int.
    (let ((subs (tl-default-subs nil (list (tl-constraint 'Num b)))))
      (should (equal (cdr (assq b subs)) (tl-tint))))
    ;; A predicate over an undetermined variable is ambiguous.
    (should (= 1 (length (tl-ambiguities
                          nil nil
                          (list (tl-constraint 'Eq (tl-tcon 'List (list a))))))))))

;;; Generalization levels

(defun tl-test--scheme-datum (src name)
  "Evaluate SRC in a fresh elaborating prelude and render NAME's scheme.
The variables of the rendered datum are renamed, since the `?N' names
`tl-type-to-datum' invents are an implementation detail."
  (let ((env (termlisp-make-env '(:elaborate t :type-check t))))
    (termlisp-load-prelude env)
    (termlisp-eval src env)
    (tl-test--alpha
     (tl-type-to-datum (tl-tscheme-type (gethash name (tl-env-type-env env)))))))

(ert-deftest tl-level-records-the-introducing-scope ()
  "A fresh variable records the scope that introduced it."
  (should (= 1 (tl-node-level (tl-fresh-tvar))))
  (let ((tl-current-level 4))
    (should (= 4 (tl-node-level (tl-fresh-tvar)))))
  ;; An explicit level is what gets recorded, not the ambient one.
  (should (= 9 (tl-node-level (tl-fresh-tvar 9))))
  ;; A variable made by hand has no level at all, and is treated as
  ;; having come before every scope.
  (should-not (tl-node-level (tl-make-var-node 'x))))

(ert-deftest tl-level-generalizes-what-is-newer ()
  "Generalization quantifies what the scope introduced, and nothing older.
A variable introduced at level L is quantifiable by a generalization
point at any level below L, and by none at L or above.  Entering a
function body is what raises the level, so a `let' sitting in a body, at
the same level as that body's own parameters, cannot quantify them --
while one further out can."
  (let* ((outer (tl-fresh-tvar 3))
         (inner (tl-fresh-tvar 4))
         (ty (tl-tarrow outer inner)))
    ;; Below both, both are new here.
    (let ((all (tl-generalized-vars ty 2)))
      (should (memq outer all))
      (should (memq inner all)))
    ;; Between them, only the deeper one.
    (should (equal (tl-generalized-vars ty 3) (list inner)))
    ;; At the deepest level or beyond, neither is new.
    (should (null (tl-generalized-vars ty 4)))
    (should (null (tl-generalized-vars ty 5)))
    ;; A hand-made variable carries no level and is never quantified.
    (should (null (tl-generalized-vars (tl-make-var-node 'x) 2)))))

(ert-deftest tl-level-prevents-scope-escape ()
  "A `Let' cannot quantify a variable its enclosing lambda introduced.
`z' is bound to `y', a parameter of `h', so `z' is monomorphic in `y''s
type.  It used to be quantified anyway: whether a variable counted as
ambient was asked of the type environment, which never mentions a
lambda's own parameters, so nothing appeared to be relying on `y''s
variable and `z' came out as `forall a. a' inside `h'.  Both `(z 1)'
and `(z \"s\")' then went through."
  ;; `z' is `y', so they share one variable: `h' is `a -> a'.
  (should (equal (tl-test--scheme-datum "(define (h y) (Let ((z y)) z))" 'h)
                 '(-> %1 %1)))
  ;; Applying `z' constrains `y' rather than being shrugged off.
  (should (equal (tl-test--scheme-datum
                  "(define (h y) (Let ((z y)) (z 1)))" 'h)
                 '(-> (-> Int %1) %1)))
  ;; Using `z' at two types is an error, as it has to be.
  (should (string-match-p
           "Cannot apply"
           (cadr (should-error
                  (tl-test--scheme-datum
                   "(define (h y) (Let ((z y)) (let ((u (z 1))) (z \"s\"))))"
                   'h))))))

(ert-deftest tl-level-keeps-let-polymorphism ()
  "A `Let' still quantifies what its own expression introduced."
  ;; The lambda in the binding expression sits inside the `Let', so its
  ;; parameter may be quantified: `id' is used at two types.
  (should (equal (tl-test--scheme-datum
                  "(define (k x) (Let ((id (lambda (v) v))) (let ((u (id 1))) (id \"s\"))))"
                  'k)
                 '(-> %1 String)))
  ;; A definition quantifies its own parameters, being a function body.
  (should (equal (tl-test--scheme-datum "(define (id2 v) v)" 'id2)
                 '(-> %1 %1))))

;;; Kind checking

(ert-deftest tl-kind-check ()
  "Constructors must be applied at their arity; datatype arities register."
  (let ((env (termlisp-make-env)))
    (should (tl-kind-check env (tl-tcon 'List (list (tl-tint)))))
    (should-error (tl-kind-check env (tl-tcon 'Int (list (tl-tint)))))
    (tl-register-datatype-types env 'Pair '((Pair a b)))
    (should (tl-kind-check env (tl-tcon 'Pair (list (tl-tint) (tl-tstring)))))
    (should-error (tl-kind-check env (tl-tcon 'Pair (list (tl-tint)))))))

(ert-deftest tl-kind-vars ()
  "Type variables get kinds from their use; inconsistent use errors."
  (let ((env (termlisp-make-env))
        (f (tl-fresh-tvar))
        (a (tl-fresh-tvar))
        (b (tl-fresh-tvar)))
    ;; `f a -> f a': f : k -> * (its result is a proper type).
    (should (tl-kind-check env (tl-tarrow (tl-tcon f (list a))
                                          (tl-tcon f (list b)))))
    (should (tl-karr-p (tl-node-kind f)))
    (should (tl-kind-star-p
             (nth 1 (tl-tcon-args (tl-kind-deref (tl-node-kind f))))))
    ;; `f a b' conflicts with f's inferred `* -> *'.
    (should-error (tl-kind-check env (tl-tcon f (list a b)))))
  ;; A kind clash between two known head variables is caught during unify.
  (let ((f (tl-fresh-tvar)) (g (tl-fresh-tvar)) (a (tl-fresh-tvar)))
    (setf (tl-node-kind f) (tl-karity 1))
    (setf (tl-node-kind g) (tl-karity 2))
    (should-error (tl-unify-types (tl-tcon f (list a)) (tl-tcon g (list a)) nil)
                  :type 'termlisp-type-error)))

(ert-deftest tl-kind-datatype ()
  "A datatype's kind is inferred from its parameters."
  (let ((env (termlisp-make-env)))
    (tl-register-datatype-types env 'Box '((Box a)))
    ;; Box : * -> *
    (should (tl-karr-p (tl-kind-of env 'Box)))
    (should (tl-kind-star-p
             (nth 0 (tl-tcon-args (tl-kind-deref (tl-kind-of env 'Box))))))
    (should (tl-kind-check env (tl-tcon 'Box (list (tl-tint)))))
    (should-error (tl-kind-check env (tl-tcon 'Box (list (tl-tint) (tl-tint)))))))

;;; Variadic function types

(ert-deftest tl-variadic-type-normalize ()
  "A `(Rest r)' domain becomes a variadic tail, including under a Pi."
  (let* ((a (tl-fresh-tvar))
         (b (tl-fresh-tvar))
         (r (tl-tint))
         (rest (tl-tcon 'Rest (list r)))
         (plain (tl-tarrow a (tl-tarrow b (tl-tarrow rest (tl-tint))))))
    (let ((n (tl-type-variadic-normalize plain)))
      (should (tl-tvariadic-p n))
      (should (equal (tl-tvariadic-fixed n) (list a b)))
      (should (eq (tl-tvariadic-rest n) r))
      (should (equal (tl-type-to-datum (tl-tvariadic-result n)) 'Int)))
    ;; A kept dependent binder must not hide the tail in its codomain.
    (let* ((cod (tl-tarrow rest (tl-tint)))
           (pi (tl-tcon 'Pi (list a (tl-tint) cod)))
           (n (tl-type-variadic-normalize pi)))
      (should (eq (tl-tcon-name n) 'Pi))
      (should (tl-tvariadic-p (nth 2 (tl-tcon-args n)))))))

;;; Constraint improvement

(ert-deftest tl-fundep-improvement ()
  "A functional dependency unifies determined predicate parameters."
  (let ((env (termlisp-make-env))
        (b1 (tl-fresh-tvar)) (b2 (tl-fresh-tvar)))
    (tl-register-class env '(class Conv (a b) nil (fundeps (a -> b))))
    (let* ((i (tl-tint))
           (c1 (tl-constraint 'Conv (tl-tcon 'Conv (list i b1))))
           (c2 (tl-constraint 'Conv (tl-tcon 'Conv (list i b2)))))
      (should (tl-improve-constraints env (list c1 c2)))
      (should (eq (tl-gnode-deref b1) (tl-gnode-deref b2)))
      ;; `a' is fixed, so the fundep determines `b': not ambiguous.
      (should (null (tl-ambiguities env nil (list c1))))
      ;; With an undetermined `a', the whole predicate is ambiguous.
      (should (= 1 (length (tl-ambiguities
                            env nil
                            (list (tl-constraint 'Conv (tl-tcon 'Conv
                                                                (list (tl-fresh-tvar) b1)))))))))))

;;; Dictionary-passing elaboration

(ert-deftest tl-dictionary-passing ()
  "Class-constrained definitions and calls elaborate with dictionaries.
A definition whose inferred scheme carries a class constraint acquires a
dictionary parameter; a call to that function threads the dictionary, and
a ground method call resolves a concrete instance dictionary."
  (let ((env (termlisp-make-env '(:elaborate t :type-check t))))
    (termlisp-load-prelude env)
    (should (equal (tl-elaborate-form
                    env
                    (car (termlisp-parse
                          "(define (twice g x) (fmap g (fmap g x)))")))
                   '(define (twice $dFunctor0 g x)
                      (fmap $dFunctor0 g (fmap $dFunctor0 g x)))))
    (should (equal (tl-elaborate-form
                    env
                    (car (termlisp-parse
                          "(fmap (lambda (x) (+ x 1)) (Just 4))")))
                   '(fmap FunctorMaybeDict (lambda (x) (+ x 1)) (Just 4))))))

(ert-deftest tl-numeric-class ()
  "Arithmetic is an overloaded class; instances are selected by operand type."
  (let ((env (termlisp-make-env '(:elaborate t :type-check t))))
    (termlisp-load-prelude env)
    (should (equal (tl-elaborate-form
                    env (car (termlisp-parse "(num-add 1 2)")))
                   '(num-add IntNumDict 1 2)))
    (should (equal (tl-elaborate-form
                    env
                    (car (termlisp-parse "(define (double x) (num-add x x))")))
                   '(define (double $dNum0 x) (num-add $dNum0 x x))))
    (termlisp-eval "(define (double x) (num-add x x))" env)
    (should (equal (termlisp-eval "(double 21)" env) 42))))

(ert-deftest tl-numeric-class-arith ()
  "The Num class covers add/sub/mul; instances resolve by operand type."
  (let ((env (termlisp-make-env '(:elaborate t :type-check t))))
    (termlisp-load-prelude env)
    (should (equal (tl-elaborate-form env (car (termlisp-parse "(num-sub 9 4)")))
                   '(num-sub IntNumDict 9 4)))
    (should (equal (tl-elaborate-form env (car (termlisp-parse "(num-mul 3 4)")))
                   '(num-mul IntNumDict 3 4)))
    (should (equal (termlisp-eval "(num-mul 3 4)" env) 12))
    (should (equal (termlisp-eval "(num-sub 9 4)" env) 5))
    (should (equal (termlisp-eval "(num-add 1.5 2.5)" env) 4.0))))

;;; Calc-backed tower arithmetic (Fraction/Complex/Bigfloat)

(ert-deftest tl-numeric-exact ()
  "Native arithmetic is untouched; exact values go through Calc."
  ;; Native fast path.
  (should (equal (tl-num-add 2 3) 5))
  (should (equal (tl-num-mul 3 4) 12))
  (should (equal (tl-num-quo 7 2) 3))
  ;; Fractions are normalised and exact.
  (should (equal (tl-fraction 2 4) '(frac 1 2)))
  (should (equal (tl-fraction-p (tl-fraction 1 3)) t))
  (should (equal (tl-num-add (tl-fraction 1 3) (tl-fraction 1 6)) '(frac 1 2)))
  (should (equal (tl-num-mul (tl-fraction 2 3) (tl-fraction 3 4)) '(frac 1 2)))
  (should (equal (tl-num-div 1 3) '(frac 1 3)))
  (should (equal (tl-num-div (tl-fraction 1 3) (tl-fraction 2 3)) '(frac 1 2)))
  ;; Complex numbers.
  (should (equal (tl-num-add (tl-complex 1 2) (tl-complex 3 -1)) '(cplx 4 1)))
  (should (equal (tl-num-mul (tl-complex 1 2) (tl-complex 3 -1)) '(cplx 5 5)))
  (should (equal (tl-num-zero-p (tl-complex 0 0)) t)))

(ert-deftest tl-numeric-bigfloat-construction ()
  "A bigfloat carries a working precision and normalises canonically."
  (should (equal (tl-bigfloat 5 10) '(float 5 0)))
  (should (equal (tl-bigfloat 0.1 5) '(float 1 -1)))
  ;; A double enters exactly, through its finite decimal expansion:
  ;; the double 0.1 is a hair above a tenth, and 25 digits show it.
  (should (equal (tl-bigfloat 0.1 25) '(float 1000000000000000055511151 -25)))
  (should (equal (tl-bigfloat (tl-bigfloat 0.1 25) 5) '(float 1 -1)))
  (should (equal (tl-bigfloat 12345 2) '(float 12 3)))
  ;; A fraction divides at the working precision.
  (should (equal (tl-bigfloat (tl-fraction 1 3) 5) '(float 33333 -5)))
  ;; Normalisation strips trailing zeros, so equal values normalise
  ;; alike whatever the precision they were built at.
  (should (equal (tl-bigfloat 100 5) (tl-bigfloat 100 10)))
  (should (equal (tl-bigfloat 5 5) (tl-bigfloat 5 10))))

(ert-deftest tl-numeric-bigfloat-construction-errors ()
  "The constructor refuses what it cannot represent."
  (should-error (tl-bigfloat 2 0) :type 'termlisp-eval-error)
  (should-error (tl-bigfloat (tl-complex 1 2) 10) :type 'termlisp-eval-error)
  (should-error (tl-bigfloat 1.0e+INF 10) :type 'termlisp-eval-error)
  (should-error (tl-bigfloat 0.0e+NaN 10) :type 'termlisp-eval-error)
  (should-error (tl-fraction 1 2.5) :type 'termlisp-eval-error)
  (should-error (tl-num-div 1 0) :type 'termlisp-eval-error)
  (should-error (tl-num-div (tl-bigfloat 1 10) 0) :type 'termlisp-eval-error))

(ert-deftest tl-numeric-bigfloat-printing ()
  "A bigfloat prints as the exact finite decimal it is."
  (should (equal (tl-bigfloat->string (tl-bigfloat 0.1 25))
                 "0.1000000000000000055511151"))
  (should (equal (tl-bigfloat->string (tl-bigfloat (tl-fraction 1 3) 12))
                 "0.333333333333"))
  (should (equal (tl-bigfloat->string (tl-bigfloat 12000 5)) "12000"))
  (should (equal (tl-bigfloat->string (tl-bigfloat -0.001 10)) "-0.001"))
  (should (equal (tl-bigfloat->string (tl-bigfloat 0 10)) "0"))
  ;; An exponent outside the double range takes scientific notation, as
  ;; Calc spells it, rather than unfolding to hundreds of digits; an
  ;; ordinary value keeps its exact positional spelling.
  (should (equal (tl-bigfloat->string '(float 413 1453)) "4.13e1455"))
  (should (equal (tl-bigfloat->string '(float 1 10)) "1e10"))
  (should (equal (tl-bigfloat->string '(float 1 -4)) "1e-4"))
  (should (equal (tl-bigfloat->string '(float 1 -3)) "0.001")))

(ert-deftest tl-numeric-shortest-radix-carries ()
  "A shortest expansion may carry into the next power of the radix.
The smallest subnormal sits close enough below that power for Dragon4
to move the exponent up, which is the representation Chez prints."
  (should (equal (tl--fraction->shortest-radix 1 (expt 2 1074) 14 5e-324)
                 '("1" . -282)))
  (should (equal (tl--fraction->shortest-radix 1 (expt 2 1074) 29 5e-324)
                 '("1" . -221)))
  (should (equal (tl--fraction->shortest-radix 1 (expt 2 1074) 34 5e-324)
                 '("1" . -211))))

(ert-deftest tl-numeric-bigfloat-arithmetic ()
  "Tower arithmetic is exact end to end.
An inexact quotient carries the working precision and `quo' truncates
to an integer."
  (should (equal (tl-num-add (tl-bigfloat 1 10) (tl-bigfloat 2 10)) '(float 3 0)))
  (should (equal (tl-num-mul (tl-bigfloat 3 10) (tl-bigfloat 3 10)) '(float 9 0)))
  (should (equal (tl-num-add (tl-bigfloat 0.5 10) 1) '(float 15 -1)))
  (should (equal (tl-num-add (tl-fraction 1 3) 0.5) 0.8333333333333333))
  (should (equal (tl-num-div (tl-bigfloat 1 10) 3) '(float 333333333333 -12)))
  (should (equal (tl-num-quo (tl-bigfloat 10 3) 3) 3))
  (should (equal (tl-num-zero-p (tl-bigfloat 0 10)) t)))

(ert-deftest tl-numeric-less-cross-representation ()
  "The order covers the whole tower by exact value, not by rounding."
  (should (equal (tl-num-less-p 1 2) t))
  ;; Calc's own mixed comparison rounds 1/10 toward the bigfloat 0.1
  ;; and then calls the equal values unequal; converting both sides to
  ;; exact fractions is what pins these to nil.
  (should (equal (tl-num-less-p (tl-fraction 1 10) (tl-bigfloat 0.1 5)) nil))
  (should (equal (tl-num-less-p (tl-bigfloat 0.1 5) (tl-fraction 1 10)) nil))
  (should (equal (tl-num-less-p 0.5 (tl-fraction 1 3)) nil))
  ;; The same double at two precisions differs, and the order sees it.
  (should (equal (tl-num-less-p (tl-bigfloat 0.1 5) (tl-bigfloat 0.1 25)) t))
  (should (equal (tl-num-less-p (tl-bigfloat 0.1 25) (tl-bigfloat 0.1 5)) nil))
  ;; 1/3 sits strictly between two neighbouring 12-digit bigfloats.
  (should (equal (tl-num-less-p
                  (tl-fraction 1 3)
                  (tl-bigfloat (tl-fraction 333333333333 1000000000000) 12))
                 nil))
  (should (equal (tl-num-less-p
                  (tl-fraction 1 3)
                  (tl-bigfloat (tl-fraction 333333333334 1000000000000) 12))
                 t))
  (should (equal (tl-num-less-p 0 (tl-bigfloat 1 10)) t))
  (should (equal (tl-num-less-p 1 (tl-bigfloat 1 10)) nil))
  (should-error (tl-num-less-p (tl-complex 1 2) 1) :type 'termlisp-eval-error))

(ert-deftest tl-aldor-exact-op-target ()
  "Only the exact domains select the Calc-backed operators."
  (should (eq (tl-aldor--exact-op-target '+ 'Fraction) 'tl-num-add))
  (should (eq (tl-aldor--exact-op-target '* 'Complex) 'tl-num-mul))
  (should (eq (tl-aldor--exact-op-target 'quo 'Fraction) 'tl-num-quo))
  (should-not (tl-aldor--exact-op-target '+ 'DoubleFloat))
  (should-not (tl-aldor--exact-op-target '+ 'Integer))
  (should-not (tl-aldor--exact-op-target 'gcd 'Fraction)))

(ert-deftest tl-nested-instance-dict ()
  "An instance with a context builds its dictionary from sub-dictionaries."
  (let ((env (termlisp-make-env)))
    (tl-register-class env '(class C (a) nil))
    (tl-register-instance env '(instance (C Int) CIntDict))
    (tl-register-instance env '(instance (C (List a)) ((C a)) c-list-dict))
    (should (equal (tl-resolve-instance-dict
                    env (tl-constraint 'C (tl-tint)) nil)
                   'CIntDict))
    (should (equal (tl-resolve-instance-dict
                    env (tl-constraint 'C (tl-tcon 'List (list (tl-tint)))) nil)
                   '(c-list-dict CIntDict)))))

(ert-deftest tl-local-dict-abstraction ()
  "A constrained local `Let' binding is abstracted over its dictionary,
and its call sites pass the resolved instance dictionary."
  (let ((env (termlisp-make-env '(:elaborate t :type-check t))))
    (termlisp-load-prelude env)
    (should (equal
             (tl-elaborate-form
              env '(Let ((f (lambda (x) (num-add x x))))
                      (Seq (f 1) (f 2))))
             '(Let ((f (lambda ($dNum0 x) (num-add $dNum0 x x))))
                   ((Seq (f IntNumDict 1) (f IntNumDict 2))))))))

;; Equirecursive kinds

(ert-deftest tl-checked-recursion-on-a-bare-environment ()
  "A recursive `define' checks on a bare environment.
The field name of `(Succ n)' parses as a type parameter, so the clause
pattern asks for the pattern variable's type to be `Nat' of itself --
the equirecursive type `mu X. Nat X', which `:occurs-check' nil admits
by design.  Kind inference must walk that cycle coinductively instead
of unfolding it until the evaluator runs out of stack; the program is
well-kinded and has to run."
  (let ((env (termlisp-make-env '(:type-check t))))
    (should (equal (termlisp-value->string
                    (termlisp-eval "(datatype Nat (Zero) (Succ n))
(define (tw (Succ n)) (Succ (tw n)))
(define (tw Zero) Zero)
(tw (Succ Zero))"
                                   env))
                   "(Succ Zero)"))))

;; Standalone requires

;; The bundled type schemes (`seq', `first', ...) register themselves
;; when `termlisp-ir-types' loads, and `termlisp-eval' -- the layer
;; whose `:type-check' path reads that table and whose
;; `termlisp-load-prelude' walks the prelude through the same path --
;; must require it.  The umbrella used to be the only module that did,
;; so a fresh image loading `termlisp-load' alone died of "Unknown
;; symbol: seq" the moment the prelude was checked.  Pin it in a fresh
;; image: this one has the umbrella loaded, which is exactly the
;; condition the defect hides behind.
(ert-deftest tl-load-standalone-typechecks-the-prelude ()
  "A fresh image with only `termlisp-load' checked the prelude."
  (let ((emacs (or (and invocation-directory
                        (expand-file-name (invocation-name) invocation-directory))
                   (executable-find (invocation-name)))))
    (skip-unless (and emacs (file-executable-p emacs)))
    (with-temp-buffer
      (let ((status
             (call-process
              emacs nil t nil "-Q" "--batch"
              "-L" (directory-file-name termlisp--directory)
              "--eval"
              (concat "(progn (require 'termlisp-load)"
                      " (termlisp-load-prelude"
                      "  (termlisp-make-env '(:type-check t)))"
                      " (princ \"prelude-ok\"))"))))
        (should (eq status 0))
        (should (string-match-p "prelude-ok" (buffer-string)))))))

;; The magic string is an editor hint: the term-lisp reader sees a `;'
;; comment and loading never writes to a source file.  The bundled
;; prelude still ships the current spelling so that an editor opens it
;; as `scheme-mode'.  The spelling is the promise: `scheme' is the
;; language a `.tls' file is written in.

(ert-deftest tl-magic-string-opens-a-tls-file-in-scheme-mode ()
  "The magic string asks for `scheme-mode', not `emacs-lisp-mode'."
  (should (string-match-p "mode: scheme" termlisp--magic-string))
  (should (commandp 'scheme-mode)))

(ert-deftest tl-prelude-ships-the-current-magic-string ()
  "`termlisp-prelude.tls' already begins with `termlisp--magic-string'."
  (with-temp-buffer
    (insert-file-contents (expand-file-name "termlisp-prelude.tls"
                                            termlisp--directory))
    (goto-char (point-min))
    (should (looking-at-p (regexp-quote termlisp--magic-string)))))

;; Native compilation byte-compiles a file in a fresh process, where
;; only that file's own `require's have been loaded; `make compile'
;; compiles all 27 in one image, where `termlisp-load' has already
;; required `termlisp-eval' -- and eval has required `termlisp-kinds' --
;; before either of these is reached.  That is why seven warnings native
;; compilation reported were invisible to the standing gate:
;; `termlisp-types' calls five kind functions from the file that
;; requires it back, `termlisp-nbe' reads two clause accessors from the
;; file that requires it, and neither can `require' its way to them.
;; The compile happens in a staging directory of symlinks so that the
;; `.elc' it writes never lands in the source tree.
(ert-deftest tl-types-and-nbe-compile-alone-without-warnings ()
  "Byte-compiling either file in its own Emacs prints no warning."
  (let ((emacs (or (and invocation-directory
                        (expand-file-name (invocation-name) invocation-directory))
                   (executable-find (invocation-name))))
        (staging (make-temp-file "tl-compile-alone" t)))
    (skip-unless (and emacs (file-executable-p emacs)))
    (unwind-protect
        (progn
          (dolist (src (directory-files termlisp--directory t
                                        "\\`termlisp.*\\.el\\'"))
            (make-symbolic-link src
                                (expand-file-name
                                 (file-name-nondirectory src) staging)))
          (dolist (file '("termlisp-types.el" "termlisp-nbe.el"))
            (with-temp-buffer
              (let ((status
                     (call-process
                      emacs nil t nil "-Q" "--batch"
                      "-L" staging "-f" "batch-byte-compile"
                      (expand-file-name file staging))))
                (should (eq status 0))
                (should-not (string-match-p "[Ww]arning" (buffer-string)))))))
      (delete-directory staging t))))

;; Typing `(' in `termlisp-repl' produced `((' -- two open parens and no
;; close -- whenever `electric-pair-mode' was on in the session, and that
;; mode is global, so the REPL inherits it from whichever buffer was
;; visited last (`termlisp-repl-mode' derives from `comint-mode', then
;; `fundamental-mode', and runs neither the hook that turns it on nor the
;; ones that turn it off).  Electric-pair asks the syntax table what the
;; partner of a character is, through `matching-paren', which reads the
;; match that `modify-syntax-entry' records as a descriptor's second
;; character -- and the REPL's descriptors gave classes only, so the
;; answer for `(' was nil and electric-pair's fallback pairs a character
;; with itself.  Closers never showed it: electric-pair steps over a
;; closer that already stands next to point instead of pairing it, which
;; is why only the left paren was reported.

(ert-deftest tl-repl-syntax-table-names-each-paren-s-partner ()
  "Every paren the REPL treats as one knows its own closing character."
  (with-syntax-table termlisp-repl-mode-syntax-table
    (dolist (pair '((?\( . ?\)) (?\) . ?\()
                    (?\[ . ?\]) (?\] . ?\[)
                    (?\{ . ?\}) (?\} . ?\{)))
      (should (eq (matching-paren (car pair)) (cdr pair))))))

(ert-deftest tl-repl-electric-pair-closes-the-paren-it-just-opened ()
  "Electric pairing closes the `(' a REPL buffer just opened."
  (skip-unless (require 'elec-pair nil t))
  (with-temp-buffer
    (termlisp-repl-mode)
    (setq-local electric-pair-mode t)
    (setq-local post-self-insert-hook
                '(electric-pair-post-self-insert-function))
    (goto-char (point-max))
    (end-of-line)
    (let ((last-command-event ?\()
          (this-command 'self-insert-command)
          (last-command 'self-insert-command))
      (self-insert-command 1))
    ;; comint marks the prompt as a field, and `line-beginning-position'
    ;; constrains itself to one; the capture wants the real line start.
    (let ((inhibit-field-text-motion t))
      (should (equal (buffer-substring-no-properties
                      (line-beginning-position) (point-max))
                     (concat termlisp-repl-prompt "()"))))))

;; Whether an input may be sent is a question about reading, and the
;; front-end asks the reader's API for the answer
;; (`termlisp-read-complete-p'), which reads with the same setup -- and
;; so the same trust boundary -- as `termlisp-parse'.

(ert-deftest tl-read-complete-p-says-when-input-may-be-sent ()
  "An unfinished input waits; an input that already reads may be sent."
  (should-not (termlisp-read-complete-p "(define (f x)"))
  (should (termlisp-read-complete-p "(define (f x) x)"))
  ;; Comments alone read to their end: there is nothing to wait for.
  (should (termlisp-read-complete-p ";; nothing but a comment"))
  ;; A lone closer will never balance.  It reads as an error rather
  ;; than running out of input, and an error is reported when the
  ;; input is evaluated -- so the input may be sent instead of waited
  ;; on.
  (should (termlisp-read-complete-p ")")))

;; A submission with no top-level forms prints nothing at the prompt:
;; the driver answers nil rather than a rendered empty value.

(ert-deftest tl-eval-submission-with-no-forms-returns-nil ()
  "An input of only comments or whitespace evaluates to nil."
  (should-not (termlisp-eval-submission ";; nothing to evaluate"))
  (should-not (termlisp-eval-submission "  \n ")))

;; The trust boundary is the grammar itself.  The reader is term-lisp's
;; own and has no `#' dispatch at all: there is no read-time evaluation
;; to disable, no label syntax to bound and no host reader extension that
;; can smuggle behaviour in.  Every non-grammar spelling is a parse
;; error, and the completeness question sends an error to evaluation
;; rather than waiting for input that would balance it.

(ert-deftest tl-reader-cannot-evaluate-at-read-time ()
  "`#.' is not syntax at all, so reading it is a parse error."
  (should-error (termlisp-parse "#. (1+ 2)") :type 'termlisp-parse-error)
  (should (termlisp-read-complete-p "#. (1+ 2)")))

(provide 'aldor-test)
;;; aldor-test.el ends here
