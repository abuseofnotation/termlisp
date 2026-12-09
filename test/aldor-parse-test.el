;;; aldor-parse-test.el --- tests for the Aldor lexer and parser -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; The lexer and parser are checked two ways.  Literal expectations pin
;; down the token stream and the normalised shapes the parser builds,
;; which is what the rest of the front end reads.  When the Aldor
;; toolchain is present, an oracle test compiles each fixture with
;; `aldor -Fap' and compares our `tl-aldor-parse-sexpr' against the
;; compiler's own unannotated tree, so the two cannot drift apart.

;;; Code:

(require 'ert)
(require 'termlisp)
(require 'termlisp-aldor-lexer)
(require 'termlisp-aldor-parse)

;;; Helpers

(defun tl-aldor-parse-test--token-summary (token)
  "Return a readable (KIND TEXT START END) summary of TOKEN."
  (list (tl-aldor-token-kind token)
        (tl-aldor-token-text token)
        (tl-aldor-token-start token)
        (tl-aldor-token-end token)))

(defun tl-aldor-parse-test--tokens (string)
  "Tokenize STRING and return summaries without the final eof token."
  (let ((tokens (append (tl-aldor-tokenize string "<t>") nil)))
    (mapcar #'tl-aldor-parse-test--token-summary (butlast tokens))))

(defun tl-aldor-parse-test--sexpr (string)
  "Parse STRING and return its unannotated s-expression shape."
  (tl-aldor-parse-sexpr (tl-aldor-parse-string string "<t>")))

(defun tl-aldor-parse-test--escape (text)
  "Rewrite Aldor |...| escapes in TEXT for the Emacs reader.
Unlike the ABN reader, this also collapses the doubled backslash that
the compiler writes inside the bars, so `|/\\|' recovers the operator
name `/\\'."
  (let ((i 0)
        (n (length text))
        (out nil))
    (while (< i n)
      (let ((char (aref text i)))
        (cond
         ((eq char ?\")
          (let ((start i))
            (setq i (1+ i))
            (while (and (< i n) (not (eq (aref text i) ?\")))
              (setq i (+ i (if (eq (aref text i) ?\\) 2 1))))
            (setq i (min (1+ i) n))
            (push (substring text start i) out)))
         ((eq char ?|)
          (let ((chars nil)
                (j (1+ i))
                (done nil))
            (while (not done)
              (cond
               ((>= j n) (setq done t))
               ((eq (aref text j) ?\\)
                (when (< (1+ j) n)
                  (push (aref text (1+ j)) chars))
                (setq j (+ j 2)))
               ((eq (aref text j) ?|)
                (setq done t)
                (setq j (1+ j)))
               (t
                (push (aref text j) chars)
                (setq j (1+ j)))))
            (dolist (ch (nreverse chars))
              (push (string ?\\ ch) out))
            (setq i j)))
         ((eq char ?\\)
          (push (string char) out)
          (when (< (1+ i) n)
            (push (string (aref text (1+ i))) out))
          (setq i (+ i 2)))
         ((eq char ??)
          (push (string ?\\ char) out)
          (setq i (1+ i)))
         (t
          (push (string char) out)
          (setq i (1+ i))))))
    (apply #'concat (nreverse out))))

(defun tl-aldor-parse-test--read-ap (file)
  "Read the `aldor -Fap' tree in FILE."
  (with-temp-buffer
    (insert (tl-aldor-parse-test--escape
             (with-temp-buffer
               (insert-file-contents file)
               (buffer-string))))
    (goto-char (point-min))
    (read (current-buffer))))

(defun tl-aldor-parse-test--compile-ap (source)
  "Return the `aldor -Fap' tree for SOURCE, or nil when Aldor fails."
  (let* ((dir (make-temp-file "tl-ap-" t))
         (as-file (expand-file-name "t.as" dir))
         (ap-file (expand-file-name "t.ap" dir)))
    (unwind-protect
        (progn
          (with-temp-file as-file (insert source))
          (let ((status (call-process (tl-aldor-program-path) nil nil nil
                                      (concat "-Fap=" ap-file)
                                      as-file)))
            (and (eq status 0)
                 (file-exists-p ap-file)
                 (tl-aldor-parse-test--read-ap ap-file))))
      (delete-directory dir t))))

;;; Lexer

(ert-deftest tl-aldor-lexer-kinds-and-positions ()
  "Identifiers, keywords and punctuation carry their text and span."
  (should (equal (tl-aldor-parse-test--tokens "f(x)")
                 '((id "f" ("<t>" 1 0) ("<t>" 1 1))
                   (op "(" ("<t>" 1 1) ("<t>" 1 2))
                   (id "x" ("<t>" 1 2) ("<t>" 1 3))
                   (op ")" ("<t>" 1 3) ("<t>" 1 4)))))
  (should (equal (tl-aldor-parse-test--tokens "if then else")
                 '((kw "if" ("<t>" 1 0) ("<t>" 1 2))
                   (kw "then" ("<t>" 1 3) ("<t>" 1 7))
                   (kw "else" ("<t>" 1 8) ("<t>" 1 12))))))

(ert-deftest tl-aldor-lexer-escape-char ()
  "`_' escapes the next character in identifiers and strings."
  (should (equal (tl-aldor-parse-test--tokens "_if if a_b \"a_b\"")
                 '((id "if" ("<t>" 1 0) ("<t>" 1 3))
                   (kw "if" ("<t>" 1 4) ("<t>" 1 6))
                   (id "ab" ("<t>" 1 7) ("<t>" 1 10))
                   (string "ab" ("<t>" 1 11) ("<t>" 1 16))))))

(ert-deftest tl-aldor-lexer-numbers ()
  "`0' and `1' are identifiers; radix, float and exponent are numbers."
  (should (equal (tl-aldor-parse-test--tokens "0 1 2 01 16rFF 1.5 1.0e10")
                 '((id "0" ("<t>" 1 0) ("<t>" 1 1))
                   (id "1" ("<t>" 1 2) ("<t>" 1 3))
                   (int "2" ("<t>" 1 4) ("<t>" 1 5))
                   (int "01" ("<t>" 1 6) ("<t>" 1 8))
                   (int "16rFF" ("<t>" 1 9) ("<t>" 1 14))
                   (float "1.5" ("<t>" 1 15) ("<t>" 1 18))
                   (float "1.0e10" ("<t>" 1 19) ("<t>" 1 25))))))

(ert-deftest tl-aldor-lexer-leading-dot-float ()
  "`.5' is a float only where a leading dot may start a number."
  (should (equal (tl-aldor-parse-test--tokens "; .5")
                 '((op ";" ("<t>" 1 0) ("<t>" 1 1))
                   (float ".5" ("<t>" 1 2) ("<t>" 1 4)))))
  ;; After a closer, the dot is a selection and the digit is `1'.
  (should (equal (tl-aldor-parse-test--tokens "].1")
                 '((op "]" ("<t>" 1 0) ("<t>" 1 1))
                   (op "." ("<t>" 1 1) ("<t>" 1 2))
                   (id "1" ("<t>" 1 2) ("<t>" 1 3))))))

(ert-deftest tl-aldor-lexer-comments-and-directives ()
  "Line comments vanish and an include line is skipped."
  (should (equal (tl-aldor-parse-test--tokens "a -- c\nb")
                 '((id "a" ("<t>" 1 0) ("<t>" 1 1))
                   (id "b" ("<t>" 2 0) ("<t>" 2 1)))))
  (should (equal (tl-aldor-parse-test--tokens "a ++ doc\nb")
                 '((id "a" ("<t>" 1 0) ("<t>" 1 1))
                   (id "b" ("<t>" 2 0) ("<t>" 2 1)))))
  (should (equal (tl-aldor-parse-test--tokens "#include \"x\"\ny")
                 '((id "y" ("<t>" 2 0) ("<t>" 2 1)))))
  ;; The pile markers survive as system tokens for the lineariser.
  (should (equal (tl-aldor-parse-test--tokens "#pile")
                 '((sys "#pile" ("<t>" 1 0) ("<t>" 1 5))))))

(ert-deftest tl-aldor-lexer-longest-operator ()
  "A multi-character operator wins over its prefix."
  (should (equal (tl-aldor-parse-test--tokens "+-> + -> .. .")
                 '((op "+->" ("<t>" 1 0) ("<t>" 1 3))
                   (op "+" ("<t>" 1 4) ("<t>" 1 5))
                   (op "->" ("<t>" 1 6) ("<t>" 1 8))
                   (op ".." ("<t>" 1 9) ("<t>" 1 11))
                   (op "." ("<t>" 1 12) ("<t>" 1 13))))))

;;; Parser shapes

(ert-deftest tl-aldor-parse-define ()
  "A definition becomes a Declare and a labelled Lambda."
  (should (equal (tl-aldor-parse-test--sexpr "f(x: Integer): Integer == x + 1")
                 '(Define
                   (Declare f (Apply -> (Declare x Integer) Integer))
                   (Lambda (Comma (Declare x Integer)) Integer
                           (Label f (Apply + x \1)))))))

(ert-deftest tl-aldor-parse-curried-define ()
  "Curried arguments nest Lambdas and arrow types left to right."
  (should (equal (tl-aldor-parse-test--sexpr
                  "g(a: Integer)(b: Integer): Integer == a + b")
                 '(Define
                   (Declare
                    g
                    (Apply -> (Declare a Integer)
                           (Apply -> (Declare b Integer) Integer)))
                   (Lambda
                    (Comma (Declare a Integer))
                    (Apply -> (Declare b Integer) Integer)
                    (Lambda (Comma (Declare b Integer)) Integer
                            (Label g (Apply + a b))))))))

(ert-deftest tl-aldor-parse-anonymous-lambda ()
  "A `+->' lambda over a declared argument has no label."
  (should (equal (tl-aldor-parse-test--sexpr
                  "s: Integer == (a: Integer): Integer +-> a")
                 '(Define (Declare s Integer)
                          (Lambda (Comma (Declare a Integer)) Integer a)))))

(ert-deftest tl-aldor-parse-dom-valued-definition ()
  "A domain-valued body wraps the declared type in `(With TYPE ())'."
  (should (equal (tl-aldor-parse-test--sexpr
                  "z: Integer == Foo add { a: Integer }")
                 '(Define (Declare z (With Integer ()))
                          (Add Foo (Declare a Integer))))))

(ert-deftest tl-aldor-parse-statements ()
  "Data-flow statements keep their statement tags."
  (should (equal (tl-aldor-parse-test--sexpr
                  "x: Integer == { if p then 1 else 2; return 3 }")
                 '(Define
                   (Declare x Integer)
                   (Sequence (If (Test p) \1 (LitInteger "2"))
                             (Return (LitInteger "3"))))))
  (should (equal (tl-aldor-parse-test--sexpr
                  "x: Integer == select y in { 1 => 2; 3 => 4 }")
                 '(Define
                   (Declare x Integer)
                   (Select y
                           (Sequence (Exit (Test \1) (LitInteger "2"))
                                     (Exit (Test (LitInteger "3"))
                                           (LitInteger "4"))))))))

(ert-deftest tl-aldor-parse-iterators ()
  "For and while iterators attach to their repeat."
  (should (equal (tl-aldor-parse-test--sexpr
                  "x: Integer == for i in l | p while q repeat i")
                 '(Define (Declare x Integer)
                          (Repeat i (For i l (Test p)) (While (Test q)))))))

(ert-deftest tl-aldor-parse-application-and-selection ()
  "Juxtaposition applies; a dot after a bracket selects."
  (should (equal (tl-aldor-parse-test--sexpr "x: Integer == f x y")
                 '(Define (Declare x Integer) (Apply f (Apply x y)))))
  (should (equal (tl-aldor-parse-test--sexpr "x: Integer == [1, 2, 3].1")
                 '(Define (Declare x Integer)
                          (Apply (Apply bracket \1 (LitInteger "2")
                                        (LitInteger "3"))
                                 \1))))
  (should (equal (tl-aldor-parse-test--sexpr "x: Boolean == not (a = b)")
                 '(Define (Declare x Boolean)
                          (Not (Test (Apply = a b)))))))

(ert-deftest tl-aldor-parse-type-coercions ()
  "Coercion, restriction and pretence keep their tags."
  (should (equal (tl-aldor-parse-test--sexpr
                  "x: Integer == a::Integer @ B pretend C")
                 '(Define (Declare x Integer)
                          (PretendTo (RestrictTo (CoerceTo a Integer) B)
                                     C)))))

(ert-deftest tl-aldor-parse-prefix-operators ()
  "A relation or additive operator with an operand is a prefix application.
A qualified operator with no operand stays a bare name, as in `<$T'."
  (should (equal (tl-aldor-parse-test--sexpr "x: Boolean == is(T)")
                 '(Define (Declare x Boolean) (Apply is T))))
  (should (equal (tl-aldor-parse-test--sexpr "x: T == -$R(1$R)")
                 '(Define (Declare x T)
                          (Apply (Qualify - R) (Qualify \1 R)))))
  (should (equal (tl-aldor-parse-test--sexpr "x: Integer == f(<$T)")
                 '(Define (Declare x Integer) (Apply f (Qualify < T))))))

(ert-deftest tl-aldor-parse-pile-label-statement ()
  "A label and its statement may share a pile line."
  (should (equal (tl-aldor-parse-test--sexpr
                  "#pile\n@L1    if p then goto L2\n       x := 1\n@L2    x := 2\n")
                 '(Sequence (Label L1 (If (Test p) (Goto L2) nil))
                            (Assign x \1)
                            (Label L2 (Assign x (LitInteger "2")))))))

(ert-deftest tl-aldor-parse-pile-escaped-newline ()
  "A trailing `_' joins the next source line to the current token line."
  (should (equal (tl-aldor-parse-test--sexpr
                  "#pile\nx: Integer == [1,_\n2]\n")
                 '(Define (Declare x Integer)
                          (Apply bracket \1 (LitInteger "2"))))))

(ert-deftest tl-aldor-parse-escaped-keyword-name ()
  "`_or' is an identifier that spells a reserved word."
  (should (equal (tl-aldor-parse-test--sexpr "#pile\n_or(a: %): % == 0\n")
                 '(Define (Declare or (Apply -> (Declare a %) %))
                          (Lambda (Comma (Declare a %)) % (Label or \0))))))

;;; Oracle against the reference parser

(defconst tl-aldor-parse-test--sources
  '("f(x: Integer): Integer == x + 1"
    "x: Integer == 1;\ny: String == \"hi\";\nz: Float == 1.5;\n"
    "a: Integer == 0;\nb: Integer == 1;\nc: Integer == 2;\n"
    "d: Integer == 2#101;\ne: String == \"a\\nb\";\n"
    "f(): Integer == 1;\ng(a: Integer)(b: Integer): Integer == a + b;\n"
    "h: (Integer -> Integer) == (a: Integer): Integer +-> a;\n"
    "i: Integer == [1, 2, 3].1;\nj: Integer == 'a, b';\n"
    "k: Integer == 1..5 by 2;\nl: Integer == a /\\ b;\n"
    "m: Integer == a \\/ b;\n"
    "p: Integer == if p then 1 else 2;\nq: Integer == { return 1; 2 };\n"
    "r: Integer == { break; 2 };\ns: Integer == { goto lbl; 2 };\n"
    "t: Integer == try f catch E in { E has Boom => -1; 3 };\n"
    "u: Integer == generate 1..5;\nv: Integer == x => y;\n"
    "w: Integer == while p repeat s;\n"
    "x: Integer == for i in l | p while q repeat i;\n"
    "y: Integer == select z in { 1 => 2; 3 => 4 };\n"
    "z: Integer == Foo add { a: Integer };\n"
    "aa: Integer == a.b.c;\nbb: Integer == a - b - c;\n"
    "cc: Integer == a ** b ** c;\n"
    "dd: Boolean == not (a = b) and p;\n"
    "ee: Integer == a::Integer @ B pretend C;\n"
    "#pile\nf(): Integer == 1\ng(): Integer == 2\n"
    "#pile\nD: with\n    a: Integer\n    b: String\n== add\n    a: Integer == 1\n    b: String == \"x\"\n"
    "#pile\nf(): () ==\n    x := 1\n    y := 2\n    x + y\n"
    "sa: Boolean == is(T);\nsb: T == extree(-$R(1$R))$R;\n"
    "sc: Integer == sort!(a, <$T);\nsd: (with, with) -> Boolean;\n"
    "se(T: with): Boolean == is(T) has g(T);\n"
    "#pile\n@L1    if p then goto L2\n       x := 1\n@L2    x := 2\n"
    "#pile\nx: Integer == [1,_\n2]\n"
    "#pile\n_or(a: %): % == 0\n"))

(ert-deftest tl-aldor-parse-matches-aldor-fap ()
  "Every fixture parses to the tree `aldor -Fap' writes."
  (skip-unless (tl-aldor-available-p))
  (dolist (source tl-aldor-parse-test--sources)
    (let ((expected (tl-aldor-parse-test--compile-ap source)))
      (should expected)
      (should (equal (tl-aldor-parse-test--sexpr source) expected)))))

(provide 'aldor-parse-test)
;;; aldor-parse-test.el ends here
