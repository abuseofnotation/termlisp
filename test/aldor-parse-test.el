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
  "`_' escapes the next character in identifiers and strings.
An escaped token starts at the escape character itself, as the
reference scanner reports it."
  (should (equal (tl-aldor-parse-test--tokens "(_if) if a_b \"a_b\"")
                 '((op "(" ("<t>" 1 0) ("<t>" 1 1))
                   (id "if" ("<t>" 1 1) ("<t>" 1 4))
                   (op ")" ("<t>" 1 4) ("<t>" 1 5))
                   (kw "if" ("<t>" 1 6) ("<t>" 1 8))
                   (id "ab" ("<t>" 1 9) ("<t>" 1 12))
                   (string "ab" ("<t>" 1 13) ("<t>" 1 18))))))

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
  "Line comments vanish; documentation lines become tokens."
  (should (equal (tl-aldor-parse-test--tokens "a -- c\nb")
                 '((id "a" ("<t>" 1 0) ("<t>" 1 1))
                   (id "b" ("<t>" 2 0) ("<t>" 2 1)))))
  (should (equal (tl-aldor-parse-test--tokens "a ++ doc\nb")
                 '((id "a" ("<t>" 1 0) ("<t>" 1 1))
                   (postdoc " doc" ("<t>" 1 2) ("<t>" 1 8))
                   (id "b" ("<t>" 2 0) ("<t>" 2 1)))))
  (should (equal (tl-aldor-parse-test--tokens "#include \"x\"\ny")
                 '((id "y" ("<t>" 2 0) ("<t>" 2 1)))))
  ;; The pile markers survive as system tokens for the lineariser.
  (should (equal (tl-aldor-parse-test--tokens "#pile")
                 '((sys "#pile" ("<t>" 1 0) ("<t>" 1 5))))))

(ert-deftest tl-aldor-lexer-doc-comments ()
  "`+++' is a pre-document and `++' a post-document.
Both keep the rest of the line, including its leading space, and `_'
is an ordinary character because the reference scanner is in a
comment."
  (should (equal (tl-aldor-parse-test--tokens "+++ pre\nx ++ post\ny")
                 '((predoc " pre" ("<t>" 1 0) ("<t>" 1 7))
                   (id "x" ("<t>" 2 0) ("<t>" 2 1))
                   (postdoc " post" ("<t>" 2 2) ("<t>" 2 9))
                   (id "y" ("<t>" 3 0) ("<t>" 3 1)))))
  (should (equal (tl-aldor-parse-test--tokens "++a_b")
                 '((postdoc "a_b" ("<t>" 1 0) ("<t>" 1 5))))))

(ert-deftest tl-aldor-lexer-longest-operator ()
  "A multi-character operator wins over its prefix."
  (should (equal (tl-aldor-parse-test--tokens "+->* +-> + -> .. .")
                 '((op "+->*" ("<t>" 1 0) ("<t>" 1 4))
                   (op "+->" ("<t>" 1 5) ("<t>" 1 8))
                   (op "+" ("<t>" 1 9) ("<t>" 1 10))
                   (op "->" ("<t>" 1 11) ("<t>" 1 13))
                   (op ".." ("<t>" 1 14) ("<t>" 1 16))
                   (op "." ("<t>" 1 17) ("<t>" 1 18))))))

(ert-deftest tl-aldor-lexer-number-edges ()
  "Radix fractions take upper-case digits; radix `0'/`1' are identifiers.
The reference scanner names the special identifiers by the digit, so a
token whose span covers `16r1' still carries the text `1'."
  (should (equal (tl-aldor-parse-test--tokens "16r1.F 16r1 16r10 2r0")
                 '((float "16r1.F" ("<t>" 1 0) ("<t>" 1 6))
                   (id "1" ("<t>" 1 7) ("<t>" 1 11))
                   (int "16r10" ("<t>" 1 12) ("<t>" 1 17))
                   (id "0" ("<t>" 1 18) ("<t>" 1 21))))))

(ert-deftest tl-aldor-lexer-blank-and-word-characters ()
  "A leading unescaped `?' is the blank token; `!/%' may appear inside.
`#' and `~' stay operator spellings that the grammar accepts as names."
  (should (equal (tl-aldor-parse-test--tokens "? a? b!c %d # ~")
                 '((blank "?" ("<t>" 1 0) ("<t>" 1 1))
                   (id "a?" ("<t>" 1 2) ("<t>" 1 4))
                   (id "b!c" ("<t>" 1 5) ("<t>" 1 8))
                   (id "%d" ("<t>" 1 9) ("<t>" 1 11))
                   (op "#" ("<t>" 1 12) ("<t>" 1 13))
                   (op "~" ("<t>" 1 14) ("<t>" 1 15))))))

(ert-deftest tl-aldor-lexer-escape-at-end ()
  "A `_' with nothing before it is an error; after whitespace it continues.
The reference scanner only recognises `_' while advancing past some
earlier character, so a file that starts with a bare `_' is refused.  A
`_' at the end of a word ends the word, and a `_' after whitespace
continues the token when a word or digit follows."
  (should (equal (tl-aldor-parse-test--tokens "a_")
                 '((id "a" ("<t>" 1 0) ("<t>" 1 1)))))
  (should-error (tl-aldor-parse-string "_" "<t>"))
  (should-error (tl-aldor-parse-string "_ x: Integer == 1;" "<t>"))
  (should-error (tl-aldor-parse-string "_if: Integer == 1;" "<t>"))
  (should (equal (tl-aldor-parse-test--sexpr "x: Integer == a_ b")
                 '(Define (Declare x Integer) ab)))
  (should (equal (tl-aldor-parse-test--sexpr "x: Integer == [1,_\n2]")
                 '(Define (Declare x Integer)
                          (Apply bracket \1 (LitInteger "2")))))
  (should (equal (tl-aldor-parse-test--sexpr "x: Integer == [1, _\n2]")
                 '(Define (Declare x Integer)
                          (Apply bracket \1 (LitInteger "2")))))
  ;; An escaped digit is the identifier named by it, not an integer.
  (should (equal (tl-aldor-parse-test--sexpr "x: Integer == [1, _2]")
                 '(Define (Declare x Integer) (Apply bracket \1 \2))))
  ;; A `_' between digits joins them into one integer.
  (should (equal (tl-aldor-parse-test--sexpr "x: Integer == 1_2")
                 '(Define (Declare x Integer) (LitInteger "12")))))

(ert-deftest tl-aldor-lexer-string-escaped-newline ()
  "An escaped newline inside a string contributes no characters."
  (should (equal (tl-aldor-parse-test--sexpr "x: String == \"a_\nb\"")
                 '(Define (Declare x String) (LitString "ab")))))

(defun tl-aldor-parse-test--ids (node)
  "Return every Id node in the annotated tree NODE."
  (cond
   ((not (consp node)) nil)
   ((eq (car node) 'Id) (list node))
   ((symbolp (car node))
    (mapcan #'tl-aldor-parse-test--ids (cdr node)))
   (t nil)))

(defun tl-aldor-parse-test--id-named (tree name)
  "Return the first Id node in TREE named NAME."
  (cl-find-if (lambda (id) (eq (tl-abn-id-name id) name))
              (tl-aldor-parse-test--ids tree)))

(defun tl-aldor-parse-test--compile-ap-include (file)
  "Return the `aldor -Fap' tree for FILE with the FriCAS algebra path."
  (let* ((dir (make-temp-file "tl-ap-inc-" t))
         (ap (expand-file-name "t.ap" dir))
         (algebra (expand-file-name "algebra" tl-aldor-fricas-dir)))
    (unwind-protect
        (progn
          (let ((status (call-process (tl-aldor-program-path) nil nil nil
                                      "-Y" algebra "-I" algebra
                                      (concat "-Fap=" ap) file)))
            (and (eq status 0)
                 (file-exists-p ap)
                 (tl-aldor-parse-test--read-ap ap))))
      (delete-directory dir t))))

(ert-deftest tl-aldor-parse-include-oracle ()
  "`#include \"fricas\"' expands to the same tree as `aldor -Fap'.
The unannotated comparison ignores positions, so it checks the header's
declarations and the including file's item together."
  (let ((algebra (expand-file-name "algebra" tl-aldor-fricas-dir)))
    (skip-unless (file-exists-p (expand-file-name "fricas.as" algebra)))
    (let* ((dir (make-temp-file "tl-inc-oracle-" t))
           (file (expand-file-name "main.as" dir)))
      (unwind-protect
          (progn
            (with-temp-file file
              (insert "#include \"fricas\"\nx: Integer == 1;\n"))
            (let ((ours (tl-aldor-parse-sexpr
                         (tl-aldor-parse-file file (list algebra))))
                  (ref (tl-aldor-parse-test--compile-ap-include file)))
              (should ref)
              (should (equal ours ref))))
        (delete-directory dir t)))))

(ert-deftest tl-aldor-parse-fricas-include ()
  "`#include \"fricas\"' parses and every Id keeps its own file and line.
The header's nodes point at `fricas.as'; the appended declaration points
at the file that includes it."
  (let ((algebra (expand-file-name "algebra" tl-aldor-fricas-dir)))
    (skip-unless (file-exists-p (expand-file-name "fricas.as" algebra)))
    (let* ((dir (make-temp-file "tl-fricas-" t))
           (file (expand-file-name "main.as" dir))
           (tree nil))
      (unwind-protect
          (progn
            (with-temp-file file
              (insert "#include \"fricas\"\nx: Integer == 1;\n"))
            (setq tree (tl-aldor-parse-file file (list algebra)))
            (let ((x (cl-find-if
                      (lambda (id)
                        (and (eq (tl-abn-id-name id) 'x)
                             (equal (tl-source-position-file
                                     (tl-abn-id-srcpos id))
                                    file)))
                      (tl-aldor-parse-test--ids tree))))
              (should (equal (tl-abn-id-srcpos x) (list file 2 0))))
            (should (equal (tl-abn-id-srcpos
                            (tl-aldor-parse-test--id-named tree 'FriCASLib))
                           (list (expand-file-name "fricas.as" algebra)
                                 4 12))))
        (delete-directory dir t)))))

(ert-deftest tl-aldor-parse-error-message ()
  "A parse error names the position, the expected token and the found one."
  (let ((message
         (condition-case err
             (progn (tl-aldor-parse-string "x: Integer == )" "<t>") nil)
           (termlisp-parse-error (error-message-string err)))))
    (should message)
    (should (string-match-p "<t>:1:14" message))
    (should (string-match-p "expected an expression" message))
    (should (string-match-p "got `)'" message))))

(ert-deftest tl-aldor-parse-recovers-multiple-errors ()
  "Top-level recovery reports every error and keeps the items that parse.
The tree is the same shape `tl-aldor-parse-string' would build from the
successful items, so a caller can report diagnostics and still inspect
the program."
  (let* ((result (tl-aldor-parse-errors
                  "x: Integer == ;\ny: Integer == ;\nz: Integer == 1;"
                  "<t>"))
         (errors (nth 1 result)))
    (should (= 2 (length errors)))
    (should (string-match-p "<t>:1:14" (nth 0 errors)))
    (should (string-match-p "<t>:2:14" (nth 1 errors)))
    (should (equal (tl-aldor-parse-sexpr (nth 0 result))
                   '(Define (Declare z Integer) \1)))))

(ert-deftest tl-aldor-parse-recovers-inside-braces ()
  "Recovery tracks braces, so the next top-level item is not swallowed."
  (let* ((result (tl-aldor-parse-errors
                  (concat "f(x: Integer): Integer == { y := ; y };\n"
                          "g(): Integer == ;\n"
                          "h(): Integer == 1;")
                  "<t>"))
         (errors (nth 1 result)))
    (should (= 2 (length errors)))
    (should (string-match-p "<t>:1:" (nth 0 errors)))
    (should (string-match-p "<t>:2:" (nth 1 errors)))
    (should (equal (tl-aldor-parse-sexpr (nth 0 result))
                   '(Define (Declare h (Apply -> (Comma) Integer))
                            (Lambda (Comma) Integer
                                    (Label h \1)))))))

(ert-deftest tl-aldor-parse-define ()
  "A definition becomes a Declare and a labelled Lambda."
  (should (equal (tl-aldor-parse-test--sexpr "f(x: Integer): Integer == x + 1")
                 '(Define
                   (Declare f (Apply -> (Declare x Integer) Integer))
                   (Lambda (Comma (Declare x Integer)) Integer
                           (Label f (Apply + x \1)))))))

(ert-deftest tl-aldor-parse-declarations ()
  "Every declaration keyword keeps the shape `aldor -Fap' writes.
`inline', `import' and `export' wrap their body in the `With' that
`abnInline'/`abnImport'/`abnExport' add, moving a bare name into the
base; `define' normalises away."
  (should (equal (tl-aldor-parse-test--sexpr "inline f")
                 '(Inline (With f nil) nil)))
  (should (equal (tl-aldor-parse-test--sexpr "inline x: Integer")
                 '(Inline (With nil (Declare x Integer)) nil)))
  (should (equal (tl-aldor-parse-test--sexpr "import from Integer")
                 '(Import nil Integer)))
  (should (equal (tl-aldor-parse-test--sexpr "import Integer from Foo")
                 '(Import (With Integer nil) Foo)))
  (should (equal (tl-aldor-parse-test--sexpr "export foo: Integer")
                 '(Export (Declare foo Integer) nil nil)))
  (should (equal (tl-aldor-parse-test--sexpr "export x: Integer from Integer")
                 '(Export (With nil (Declare x Integer)) Integer nil)))
  (should (equal (tl-aldor-parse-test--sexpr
                  "extend Integer: with { zz: Integer }")
                 '(Extend (Declare Integer
                                   (With nil (Declare zz Integer))))))
  (should (equal (tl-aldor-parse-test--sexpr "local x: Integer")
                 '(Local (Declare x Integer))))
  (should (equal (tl-aldor-parse-test--sexpr "free y") '(Free y)))
  (should (equal (tl-aldor-parse-test--sexpr "fluid z: Integer")
                 '(Fluid (Declare z Integer))))
  (should (equal (tl-aldor-parse-test--sexpr "default d") '(Default d)))
  (should (equal (tl-aldor-parse-test--sexpr "fix fx") '(Fix fx)))
  (should (equal (tl-aldor-parse-test--sexpr "define D: with { a: Integer }")
                 '(Declare D (With nil (Declare a Integer)))))
  ;; A macro is expanded away before `-Fap', so its node reduces to
  ;; the `Nothing' placeholder the reference prints as `()'.
  (should (equal (tl-aldor-parse-test--sexpr "macro m == x") nil))
  (should (equal (tl-aldor-parse-test--sexpr "macro { m == x; n == y }")
                 '(Sequence nil nil))))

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

(ert-deftest tl-aldor-parse-packed-lambda ()
  "A `+->*' lambda keeps all parameters in one `Comma' and is PLambda.
Unlike `+->', the packed form is the multi-argument lambda the
reference parser writes as `PLambda'."
  (should (equal (tl-aldor-parse-test--sexpr
                  "p: Integer == (a: Integer, b: Integer): Integer +->* a + b")
                 '(Define (Declare p Integer)
                          (PLambda (Comma (Declare a Integer)
                                          (Declare b Integer))
                                   Integer
                                   (Apply + a b))))))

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

;;; Documentation comments

(ert-deftest tl-aldor-parse-builds-documents ()
  "Pre-documents and post-documents become DocText before normalisation.
`abnDocumented' erases the wrapper and keeps the text as metadata, so
the public tree has no `Documented' node; this test inspects the tree
the parser builds first."
  (let* ((tokens (tl-aldor-parse--layout
                  (tl-aldor-tokenize "+++ pre\nf: Integer == 1;\n" "<t>")))
         (parser (tl-aldor-parser--make :tokens tokens))
         (node (tl-aldor-parse--labeled-sequence parser nil t)))
    (should (tl-abn-node-p node 'Documented))
    (should (tl-abn-node-p (nth 2 node) 'DocText))
    (should (equal (nth 1 (nth 2 node)) " pre\n"))
    (should (tl-abn-node-p (nth 1 node) 'Define))))

;;; Oracle against the reference parser

(defconst tl-aldor-parse-test--sources
  '("f(x: Integer): Integer == x + 1"
    "x: Integer == 1;\ny: String == \"hi\";\nz: Float == 1.5;\n"
    "a: Integer == 0;\nb: Integer == 1;\nc: Integer == 2;\n"
    "d: Integer == 2#101;\ne: String == \"a\\nb\";\n"
    "f(): Integer == 1;\ng(a: Integer)(b: Integer): Integer == a + b;\n"
    "h: (Integer -> Integer) == (a: Integer): Integer +-> a;\n"
    "p: Integer == (a: Integer, b: Integer): Integer +->* a + b;\n"
    ;; A1: two domains exporting the same name, a parameterized domain,
    ;; a category default, and a compile-time `has' test.
    "A: with { double: Integer -> Integer } == add { double(x: Integer): Integer == x + x };\nB: with { double: Integer -> Integer } == add { double(x: Integer): Integer == x * x };\n"
    "P(T: Type): with { id: T -> T } == add { id(x: T): T == x };\n"
    "define C: Category == with {\n  dflt: Integer -> Integer;\n  default dflt(n: Integer): Integer == n + 1;\n}\nA: C == add { }\n"
    "C: Category == with { xx: Integer; }\nD: with { yy: Integer; } == add { yy: Integer == 1; }\nf(): Boolean == D has C;\n"
    ;; A2: an `extend' body contributes real definitions.
    "extend Integer: with { zzz: Integer } == add { zzz: Integer == 1; };\n"
    ;; A3: several clauses of one operation, including a literal pattern.
    "f(0): Integer == 1;\nf(n: Integer): Integer == n;\n"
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
    "#pile\n_or(a: %): % == 0\n"
    "x: Float == 16r1.Fe2;\ny: Integer == 16r1;\nz: Integer == 16r10;\n"
    "x: String == \"a_\nb\";\n"
    "x: Integer == [1,_\n2];\n"
    "x: Integer == #;\ny: Integer == ~;\n"
    "f(a?, b!c, %d);\n"
    "import from Integer;\nimport Integer from Foo;\n"
    "inline f;\ninline x: Integer;\n"
    "export foo: Integer;\nexport x: Integer from Integer;\n"
    "extend Integer: with { zz: Integer };\nlocal x: Integer;\n"
    "free y;\nfluid z: Integer;\ndefault d;\nfix fx;\n"
    "define D: with { a: Integer };\n"
    "x: Integer == a_ b;\ny: Integer == a_-b;\nz: Integer == a_2b;\n"
    "x: Integer == 1_2;\ny: Integer == 1_a;\nz: Integer == 16rG;\n"
    "x: Integer == 1..2;\ny: Integer == 1.x;\nz: Integer == f.1.5;\n"
    "x: Integer == f\n.5;\n"
    "x: Integer == f .5;\ny: Integer == (f).5;\n"
    "+++ Doc for f\nf(x: Integer): Integer == x;\n"
    "f: Integer == 1;\n+++ Doc for g\ng: Integer == 2;\n"
    "f: Integer == 1;\n++ post doc for f\ng: Integer == 2;\n"
    "+++ first line\n+++ second line\nf: Integer == 1;\n"
    "C: Category == with { a: Integer ++ doc for a\n; b: Integer; }\n"
    "#pile\n+++ doc\nf: Integer == 3\ng: Integer == 4\n"
    "#pile\nf: Integer == 3 ++ doc for f\ng: Integer == 4\n"
    ;; Macro expansion, as `macEx' performs it before `-Fap'.
    "macro m == 5;\nf(): Integer == m;\n"
    "macro inc(x) == x + 1;\nf(): Integer == inc 2;\n"
    "macro { m == 1; n == 2 };\nf(): Integer == m + n;\n"
    "macro m == 1;\nmacro n == m + 1;\nf(): Integer == n;\n"
    "macro twice == (x + x where x == 3);\nf(): Integer == twice;\n"
    "macro id(x) == x;\nf(): Integer == id 5;\n"
    "macro m == inc(inc 1);\nmacro inc(x) == x + 1;\nf(): Integer == m;\n"
    "macro f(x) == x + 1;\ng(a: Integer): Integer == f(f a);\n"
    "macro a(x) == b x;\nmacro b(x) == x + 1;\nf(): Integer == a 3;\n"
    ;; `==>' defines a macro too, including the curried form.
    "Rep ==> Integer;\nx: Rep == 3;\n"
    "f(x) ==> x + 1;\ng(): Integer == f 2;\n"
    "f(a)(b) ==> a + b;\ng(): Integer == f(1)(2);\n"
    ;; Macro bodies may build local definitions and where blocks.
    "macro f(x) == (x + 1 where { y == x; z == y });\nh(): Integer == f 2;\n"
    "macro f(x) == (g(y: Integer): Integer == y + x);\nh(): Integer == { f 1; g 2 };\n"
    "macro f(x) == x + x;\nh(): Integer == f(1 + 2);\n"))

(ert-deftest tl-aldor-parse-matches-aldor-fap ()
  "Every fixture parses to the tree `aldor -Fap' writes."
  (skip-unless (tl-aldor-available-p))
  (dolist (source tl-aldor-parse-test--sources)
    (let ((expected (tl-aldor-parse-test--compile-ap source)))
      (should expected)
      (should (equal (tl-aldor-parse-test--sexpr source) expected)))))

(provide 'aldor-parse-test)
;;; aldor-parse-test.el ends here
