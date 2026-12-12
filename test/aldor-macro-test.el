;;; aldor-macro-test.el --- tests for Aldor macro expansion -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; `termlisp-aldor-macro' mirrors `macex.c': it removes macro
;; definitions and substitutes a definition at each use site.  The
;; literal expectations pin the shapes down without the toolchain; the
;; oracle test in `aldor-parse-test' compares the same programs with
;; `aldor -Fap'.

;;; Code:

(require 'ert)
(require 'termlisp)
(require 'termlisp-aldor-parse)

(defun tl-aldor-macro-test--sexpr (source)
  "Parse SOURCE and return its macro-expanded s-expression shape."
  (tl-aldor-parse-sexpr (tl-aldor-parse-string source "<t>")))

(ert-deftest tl-aldor-macro-expands-body-definition ()
  "A `macro m == e' definition is removed and `m' becomes `e'."
  (should (equal (tl-aldor-macro-test--sexpr
                  "macro m == 5;\nf(): Integer == m;")
                 '(Sequence
                   nil
                   (Define (Declare f (Apply -> (Comma) Integer))
                           (Lambda (Comma) Integer
                                   (Label f (LitInteger "5"))))))))

(ert-deftest tl-aldor-macro-expands-parameterized-definition ()
  "A `macro f(x) == e' definition substitutes its argument for `x'."
  (should (equal (tl-aldor-macro-test--sexpr
                  "macro inc(x) == x + 1;\nf(): Integer == inc 2;")
                 '(Sequence
                   nil
                   (Define (Declare f (Apply -> (Comma) Integer))
                           (Lambda (Comma) Integer
                                   (Label f (Apply + (LitInteger "2") \1))))))))

(ert-deftest tl-aldor-macro-expands-block-definitions-in-order ()
  "A block defines several macros, each visible to the next use."
  (should (equal (tl-aldor-macro-test--sexpr
                  "macro { m == 1; n == m + 1 };\nf(): Integer == n;")
                 '(Sequence
                   (Sequence nil nil)
                   (Define (Declare f (Apply -> (Comma) Integer))
                           (Lambda (Comma) Integer
                                   (Label f (Apply + \1 \1))))))))

(ert-deftest tl-aldor-macro-expands-forward-references-at-use ()
  "A macro body may name a macro defined before the body is used."
  (should (equal (tl-aldor-macro-test--sexpr
                  (concat "macro a(x) == b x;\n"
                          "macro b(x) == x + 1;\n"
                          "f(): Integer == a 3;"))
                 '(Sequence
                   nil nil
                   (Define (Declare f (Apply -> (Comma) Integer))
                           (Lambda (Comma) Integer
                                   (Label f (Apply + (LitInteger "3") \1))))))))

(ert-deftest tl-aldor-macro-does-not-expand-a-later-definition ()
  "Source order is the macro scope: a use before its definition stays."
  (should (equal (tl-aldor-macro-test--sexpr
                  "f(): Integer == m;\nmacro m == 1;")
                 '(Sequence
                   (Define (Declare f (Apply -> (Comma) Integer))
                           (Lambda (Comma) Integer (Label f m)))
                   nil))))

(ert-deftest tl-aldor-macro-expands-nested-uses ()
  "Expanded bodies are expanded again, including nested definitions."
  (should (equal (tl-aldor-macro-test--sexpr
                  (concat "macro id(x) == x;\n"
                          "f(): Integer == id(id 5);"))
                 '(Sequence
                   nil
                   (Define (Declare f (Apply -> (Comma) Integer))
                           (Lambda (Comma) Integer
                                   (Label f (LitInteger "5"))))))))

(ert-deftest tl-aldor-macro-expands-inside-define-and-where ()
  "Expansion descends into definitions, lambdas and where clauses."
  (should (equal (tl-aldor-macro-test--sexpr
                  (concat "macro m == 2;\n"
                          "f(x: Integer): Integer == (m + x where y == m);"))
                 '(Sequence
                   nil
                   (Define
                    (Declare f (Apply -> (Declare x Integer) Integer))
                    (Lambda
                     (Comma (Declare x Integer))
                     Integer
                     (Label f
                            (Where (Define y (LitInteger "2"))
                                   (Apply + (LitInteger "2") x)))))))))

(ert-deftest tl-aldor-macro-expands-arrow-definition ()
  "A top-level `f(x) ==> e' definition is a macro, not a function."
  (should (equal (tl-aldor-macro-test--sexpr
                  "f(x) ==> x + 1;\ng(): Integer == f 2;")
                 '(Sequence
                   nil
                   (Define (Declare g (Apply -> (Comma) Integer))
                           (Lambda (Comma) Integer
                                   (Label g (Apply + (LitInteger "2") \1))))))))

(ert-deftest tl-aldor-macro-expands-curried-arrow-definition ()
  "Each curried parameter of an `==>' definition becomes an MLambda."
  (should (equal (tl-aldor-macro-test--sexpr
                  "f(a)(b) ==> a + b;\ng(): Integer == f(1)(2);")
                 '(Sequence
                   nil
                   (Define (Declare g (Apply -> (Comma) Integer))
                           (Lambda (Comma) Integer
                                   (Label g (Apply + \1 (LitInteger "2")))))))))

(ert-deftest tl-aldor-macro-expands-a-type-alias ()
  "`Rep ==> Integer' substitutes the type in later declarations."
  (should (equal (tl-aldor-macro-test--sexpr
                  "Rep ==> Integer;\nx: Rep == 3;")
                 '(Sequence
                   nil
                   (Define (Declare x Integer) (LitInteger "3"))))))

(ert-deftest tl-aldor-macro-expands-definitions-from-an-include ()
  "Macros defined in an included file are visible after `#include'."
  (let* ((dir (make-temp-file "tl-aldor-inc-" t))
         (header (expand-file-name "macros.as" dir))
         (main (expand-file-name "main.as" dir)))
    (unwind-protect
        (progn
          (with-temp-file header
            (insert "macro inc(x) == x + 1;\nmacro five == 5;\n"))
          (with-temp-file main
            (insert "#include \"macros\"\nf(): Integer == inc five;\n"))
          (should (equal (tl-aldor-parse-sexpr
                          (tl-aldor-parse-file main (list dir)))
                         '(Sequence
                           nil nil
                           (Define (Declare f (Apply -> (Comma) Integer))
                                   (Lambda (Comma) Integer
                                           (Label f (Apply + (LitInteger "5")
                                                           \1))))))))
      (delete-directory dir t))))

(ert-deftest tl-aldor-macro-refuses-recursive-expansion ()
  "A macro that expands to itself signals a positioned parse error."
  (let ((err (should-error
              (tl-aldor-macro-test--sexpr
               "macro m == m;\nf(): Integer == m;")
              :type 'termlisp-parse-error)))
    (should (string-match-p "expands to itself"
                            (error-message-string err)))))

(ert-deftest tl-aldor-macro-refuses-wrong-argument-count ()
  "A parameterized macro checks how many arguments it receives."
  (let ((err (should-error
              (tl-aldor-macro-test--sexpr
               "macro f(x) == x;\ng(): Integer == f(1, 2);")
              :type 'termlisp-parse-error)))
    (should (string-match-p "expected 1 argument, got 2"
                            (error-message-string err)))))

(ert-deftest tl-aldor-macro-alphaconverts-parameters ()
  "A macro parameter never keeps its written name in the result.
(The fresh symbol is an uninterned Id name rather than the argument.)"
  (let* ((tree (tl-aldor-parse-string
                "macro id(x) == x;\nf(): Integer == id 5;" "<t>"))
         (expanded (tl-aldor-macro-expand tree))
         (body (nth 2 (nth 2 expanded))))
    (should (tl-abn-node-p body 'Lambda))
    ;; The expansion is the literal, so no parameter symbol survives.
    (should (equal (tl-aldor-parse-sexpr body)
                   '(Lambda (Comma) Integer
                            (Label f (LitInteger "5")))))))

(provide 'aldor-macro-test)
;;; aldor-macro-test.el ends here
