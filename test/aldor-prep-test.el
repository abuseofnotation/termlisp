;;; aldor-prep-test.el --- tests for the Aldor includer and pile layout -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; Two passes sit between Aldor text and the parser: the includer, which
;; expands `#include' and selects the active `#if' branches, and the
;; lineariser, which turns the indentation of `#pile' sections into the
;; same block markers the reference compiler uses.  These tests pin down
;; the text the includer emits, with its file and line origins, and the
;; token stream the lineariser emits.

;;; Code:

(require 'cl-lib)
(require 'ert)
(require 'termlisp)
(require 'termlisp-aldor-prep)
(require 'termlisp-aldor-linear)

;;; Helpers

(defun tl-aldor-prep-test--texts (lines)
  "Return the text of each (TEXT FILE LINE) triple in LINES."
  (mapcar #'car (append lines nil)))

(defun tl-aldor-prep-test--write (directory name text)
  "Write TEXT to NAME inside DIRECTORY and return the file name."
  (let ((file (expand-file-name name directory)))
    (with-temp-file file (insert text))
    file))

(defun tl-aldor-prep-test--markers (tokens)
  "Return the layout markers of TOKENS as a list of texts."
  (cl-loop for token across tokens
           when (eq (tl-aldor-token-kind token) 'sys)
           collect (tl-aldor-token-text token)))

;;; Includer

(ert-deftest tl-aldor-prep-conditional-branches ()
  "Only the branch selected by the asserted properties survives."
  (should (equal (tl-aldor-prep-test--texts
                  (tl-aldor-preprocess-string
                   "#if A\none\n#else\ntwo\n#endif\n" "<t>" nil '("A")))
                 '("one")))
  (should (equal (tl-aldor-prep-test--texts
                  (tl-aldor-preprocess-string
                   "#if A\none\n#else\ntwo\n#endif\n" "<t>"))
                 '("two"))))

(ert-deftest tl-aldor-prep-nested-conditionals ()
  "An inner conditional is active only inside its enclosing branch."
  (let ((source (concat "#if A\na\n"
                        "#if B\nab\n#else\nanotb\n#endif\n"
                        "#else\nnota\n#endif\n")))
    (should (equal (tl-aldor-prep-test--texts
                    (tl-aldor-preprocess-string source "<t>" nil '("A")))
                   '("a" "anotb")))
    (should (equal (tl-aldor-prep-test--texts
                    (tl-aldor-preprocess-string source "<t>" nil '("B")))
                   '("nota")))))

(ert-deftest tl-aldor-prep-elseif-and-assert ()
  "`#elseif' picks the first true branch, and `#unassert' turns it off."
  (let ((source (concat "#if A\na\n#elseif B\nb\n#else\nc\n#endif\n")))
    (should (equal (tl-aldor-prep-test--texts
                    (tl-aldor-preprocess-string source "<t>" nil '("A" "B")))
                   '("a")))
    (should (equal (tl-aldor-prep-test--texts
                    (tl-aldor-preprocess-string source "<t>" nil '("B")))
                   '("b"))))
  (should (equal (tl-aldor-prep-test--texts
                  (tl-aldor-preprocess-string
                   "#assert A\n#if A\none\n#endif\n#unassert A\n#if A\ntwo\n#else\nthree\n#endif\n"
                   "<t>"))
                 '("one" "three"))))

(ert-deftest tl-aldor-prep-line-directive ()
  "`#line' renumbers the lines that follow it."
  (let* ((dir (make-temp-file "tl-prep-line-" t))
         (file (tl-aldor-prep-test--write
                dir "t.as" "a\n#line 10 \"renamed\"\nb\nc\n")))
    (unwind-protect
        (should (equal (append (tl-aldor-preprocess-file file) nil)
                       (list (list "a" file 1)
                             (list "b" "renamed" 10)
                             (list "c" "renamed" 11))))
      (delete-directory dir t))))

(ert-deftest tl-aldor-prep-include-once ()
  "A file is included once; `#reinclude' brings it back."
  (let* ((dir (make-temp-file "tl-prep-include-" t)))
    (unwind-protect
        (let ((main (tl-aldor-prep-test--write
                     dir "main.as" "a\n#include \"b\"\n#include \"b\"\n#reinclude \"b\"\nc\n"))
              (other (tl-aldor-prep-test--write dir "b.as" "b\n")))
          (should (equal (append (tl-aldor-preprocess-file main) nil)
                         (list (list "a" main 1)
                               (list "b" other 1)
                               (list "b" other 1)
                               (list "c" main 5)))))
      (delete-directory dir t))))

(ert-deftest tl-aldor-prep-include-directory ()
  "`#includeDir' adds a directory relative to the including file."
  (let* ((dir (make-temp-file "tl-prep-dir-" t))
         (sub (expand-file-name "inc" dir)))
    (unwind-protect
        (progn
          (make-directory sub)
          (tl-aldor-prep-test--write sub "c.as" "c\n")
          (should (equal (tl-aldor-prep-test--texts
                          (tl-aldor-preprocess-string
                           "#includeDir \"inc\"\n#include \"c\"\n#include \"c\"\n#reinclude \"c\"\n"
                           (expand-file-name "x.as" dir)))
                         '("c" "c"))))
      (delete-directory dir t))))

(ert-deftest tl-aldor-prep-keeps-pile-markers ()
  "`#pile' and `#endpile' survive; the other directives do not."
  (should (equal (tl-aldor-prep-test--texts
                  (tl-aldor-preprocess-string
                   "a\n#assert X\n#if X\n#pile\nb\n#endpile\n#endif\nc\n"
                   "<t>"))
                 '("a" "#pile" "b" "#endpile" "c"))))

(ert-deftest tl-aldor-prep-syscmd-error ()
  "An active `#error' is fatal; an inactive one is ignored."
  (let ((failure (condition-case err
                     (tl-aldor-preprocess-string "#error stop now\n" "<t>")
                   (error err))))
    (should failure)
    (should (string-match-p "stop now" (error-message-string failure))))
  (should (equal (tl-aldor-prep-test--texts
                  (tl-aldor-preprocess-string
                   "#if Missing\n#error hidden\n#endif\nx\n" "<t>"))
                 '("x"))))

(ert-deftest tl-aldor-prep-syscmd-quit ()
  "`#quit' signals the dedicated condition."
  (should (eq (condition-case nil
                  (progn (tl-aldor-preprocess-string "#quit\nx\n" "<t>")
                         nil)
                (termlisp-aldor-quit 'quit))
              'quit)))

(ert-deftest tl-aldor-prep-syscmd-library ()
  "Library directives are checked only in an active branch."
  (should (equal (tl-aldor-prep-test--texts
                  (tl-aldor-preprocess-string
                   (concat "#library Foo \"libfoo.al\"\n"
                           "#libraryDir \"lib\"\n#mystery x\nx\n")
                   "<t>"))
                 '("x")))
  (should-error (tl-aldor-preprocess-string
                 "#library Foo libfoo.al\nx\n" "<t>"))
  (should-error (tl-aldor-preprocess-string
                 "#libraryDir lib\nx\n" "<t>"))
  (should (equal (tl-aldor-prep-test--texts
                  (tl-aldor-preprocess-string
                   (concat "#if Missing\n#library Foo libfoo.al\n"
                           "#libraryDir lib\n#endif\nx\n")
                   "<t>"))
                 '("x"))))

;;; Pile layout

(ert-deftest tl-aldor-layout-markers ()
  "Sibling lines become a settab/backset/backtab block."
  (should (equal (tl-aldor-prep-test--markers
                  (tl-aldor-parse--layout
                   (tl-aldor-tokenize
                    "#pile\nf(): Integer == 1\ng(): Integer == 2\n" "<t>")))
                 '("#settab" "#backset" "#backtab"))))

(ert-deftest tl-aldor-layout-siblings ()
  "A pile of same-indent definitions is one sequence."
  (should (equal (tl-aldor-parse-sexpr
                  (tl-aldor-parse-string
                   "#pile\nf(): Integer == 1\ng(): Integer == 2\n" "<t>"))
                 '(Sequence
                   (Define (Declare f (Apply -> (Comma) Integer))
                           (Lambda (Comma) Integer
                                   (Label f \1)))
                   (Define (Declare g (Apply -> (Comma) Integer))
                           (Lambda (Comma) Integer
                                   (Label g (LitInteger "2"))))))))

(ert-deftest tl-aldor-layout-nesting ()
  "Deeper lines nest; a dedent closes the block and resumes the line."
  (should (equal (tl-aldor-parse-sexpr
                  (tl-aldor-parse-string
                   (concat "#pile\nD: with\n    a: Integer\n    b: String\n"
                           "== add\n    a: Integer == 1\n    b: String == \"x\"\n")
                   "<t>"))
                 '(Define
                   (Declare D (With nil (Sequence (Declare a Integer)
                                                  (Declare b String))))
                   (Add nil (Sequence (Define (Declare a Integer) \1)
                                      (Define (Declare b String)
                                              (LitString "x"))))))))

(ert-deftest tl-aldor-layout-body ()
  "A piled body is a sequence of statements."
  (should (equal (tl-aldor-parse-sexpr
                  (tl-aldor-parse-string
                   "#pile\nf(): () ==\n    x := 1\n    y := 2\n    x + y\n"
                   "<t>"))
                 '(Define
                   (Declare f (Apply -> (Comma) (Comma)))
                   (Lambda (Comma) (Comma)
                           (Label f (Sequence (Assign x \1)
                                              (Assign y (LitInteger "2"))
                                              (Apply + x y))))))))

(ert-deftest tl-aldor-layout-missing-endpile ()
  "A pile that reaches end of file is closed implicitly."
  (should (equal (tl-aldor-prep-test--markers
                  (tl-aldor-parse--layout
                   (tl-aldor-tokenize
                    "#pile\nf(): Integer == 1\ng(): Integer == 2\n" "<t>")))
                 '("#settab" "#backset" "#backtab"))))

(ert-deftest tl-aldor-layout-ignores-braces ()
  "Line breaks inside `{ ... }' do not become block markers."
  (should (equal (tl-aldor-parse-sexpr
                  (tl-aldor-parse-string
                   "#pile\nf(): () == { x := 1\n y := 2; x }\n" "<t>"))
                 '(Define
                   (Declare f (Apply -> (Comma) (Comma)))
                   (Lambda (Comma) (Comma)
                           (Label f (Sequence
                                     (Assign x (Assign (Apply \1 y)
                                                       (LitInteger "2")))
                                     x)))))))

(provide 'aldor-prep-test)
;;; aldor-prep-test.el ends here
