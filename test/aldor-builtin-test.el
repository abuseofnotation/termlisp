;;; aldor-builtin-test.el --- tests for the in-process Aldor parser path -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; `tl-aldor-compile-file' normally shells out to `aldor -Fabn'.  With
;; `:parser 'builtin' it instead runs prep, lex, layout, parse, macro
;; expansion, the scope pass and lower in process.  The scope pass
;; recovers written declarations and the expression types the lowering
;; reads (local lambdas, application results, bracket values); the
;; reference compiler is the oracle for the lowered forms, and
;; `:fallback' covers what neither can recover.

;;; Code:

(require 'ert)
(require 'termlisp)
(require 'termlisp-aldor-parse)

(defconst tl-aldor-builtin-test--source
  (concat "#include \"fricas\"\n"
          "b4f(x: Integer): Integer == x + 1;\n"
          "b4g(): Integer == b4f 2;\n"
          "b4x: Integer == 3;\n"
          "b4y(): Integer == b4x + 1;\n"
          "b4k(n: Integer): Integer == if n > 0 then n else -n;\n"
          "b4w(n: Integer): Integer == {\n"
          "  r: Integer := 0;\n"
          "  while n > 0 repeat { r := r + n; n := n - 1 };\n"
          "  r\n"
          "};\n")
  "A macro-free program whose lowering needs no inferred syme types.")

(defun tl-aldor-builtin-test--write (source)
  "Write SOURCE to a fresh .as file and return its name.
The caller owns the containing directory."
  (let ((file (make-temp-file "tl-builtin-" nil ".as")))
    (with-temp-file file (insert source))
    file))

(defun tl-aldor-builtin-test--builtin-forms (as-file)
  "Lower AS-FILE through the built-in front end."
  (let* ((tree (tl-aldor-scope-annotate
                (tl-aldor-macro-expand
                 (tl-aldor-parse-file
                  as-file (list (tl-aldor-fricas-algebra-dir))))))
         (abn (tl-abn--make :tree tree)))
    (tl-aldor-lower abn)))

(defun tl-aldor-builtin-test--reference-forms (as-file)
  "Lower AS-FILE through `aldor -Fabn'."
  (let ((abn (make-temp-file "tl-builtin-ref-" nil ".abn")))
    (unwind-protect
        (progn
          (tl-aldor--run-compiler as-file abn "fricas")
          (tl-aldor-lower-abn-file abn))
      (delete-file abn))))

(ert-deftest tl-aldor-builtin-expands-macro-definitions ()
  "Macro definitions become Nothing and uses are substituted.
This mirrors `macEx' removing compiled-away macros before `-Fabn'."
  (let* ((tree (tl-aldor-parse-string
                (concat "macro m == 1;\n"
                        "x: Integer == 2;\n"
                        "macro { n == 3; o == 4 };\n"
                        "y: Integer == m + n + o;")
                "<t>"))
         (expanded (tl-aldor-macro-expand tree)))
    (should (tl-abn-node-p expanded 'Sequence))
    (should (equal (mapcar #'car (cdr expanded))
                   '(Nothing Define Sequence Define)))
    (let ((y (nth 4 expanded)))
      (should (tl-abn-node-p y 'Define))
      (should (equal (tl-aldor-parse-sexpr (nth 2 y))
                     '(Apply + (Apply + \1 (LitInteger "3"))
                             (LitInteger "4")))))))

(ert-deftest tl-aldor-builtin-lowering-matches-reference ()
  "The built-in path lowers a macro-free file to the same forms."
  (skip-unless (tl-aldor-available-p))
  (let ((as-file (tl-aldor-builtin-test--write
                  tl-aldor-builtin-test--source)))
    (unwind-protect
        (should (equal (tl-aldor-builtin-test--builtin-forms as-file)
                       (tl-aldor-builtin-test--reference-forms as-file)))
      (delete-file as-file))))

(defconst tl-aldor-builtin-test--macro-source
  (concat "#include \"fricas\"\n"
          "macro inc(x) == x + 1;\n"
          "macro five == 5;\n"
          "b4m1(): Integer == inc 2;\n"
          "macro twice(x) == inc(inc x);\n"
          "b4m2(): Integer == twice five;\n")
  "A program whose definitions use compile-time macros.")

(ert-deftest tl-aldor-builtin-lowers-macros-like-reference ()
  "Expanded macros lower to the same forms as `aldor -Fabn'."
  (skip-unless (tl-aldor-available-p))
  (let ((as-file (tl-aldor-builtin-test--write
                  tl-aldor-builtin-test--macro-source)))
    (unwind-protect
        (should (equal (tl-aldor-builtin-test--builtin-forms as-file)
                       (tl-aldor-builtin-test--reference-forms as-file)))
      (delete-file as-file))))

(ert-deftest tl-aldor-builtin-compiles-macros-and-runs ()
  "`tl-aldor-compile-file :parser builtin' runs expanded macros."
  (skip-unless (tl-aldor-available-p))
  (let* ((as-file (tl-aldor-builtin-test--write
                   tl-aldor-builtin-test--macro-source))
         (el-file (concat (file-name-sans-extension as-file) ".el")))
    (unwind-protect
        (progn
          (let ((source (tl-aldor-compile-file
                         as-file :parser 'builtin :fallback nil
                         :library "fricas")))
            (should (null tl-aldor--last-fallback-reason))
            (with-temp-file el-file (insert source))
            (load el-file nil t))
          (should (equal (funcall 'b4m1) 3))
          (should (equal (funcall 'b4m2) 7)))
      (ignore-errors (delete-file el-file))
      (delete-file as-file))))

(ert-deftest tl-aldor-builtin-compiles-and-runs ()
  "`tl-aldor-compile-file :parser builtin' produces callable Lisp."
  (skip-unless (tl-aldor-available-p))
  (let* ((as-file (tl-aldor-builtin-test--write
                   tl-aldor-builtin-test--source))
         (el-file (concat (file-name-sans-extension as-file) ".el")))
    (unwind-protect
        (progn
          (let ((source (tl-aldor-compile-file
                         as-file :parser 'builtin :fallback nil
                         :library "fricas")))
            (should (null tl-aldor--last-fallback-reason))
            (should (string-match-p "(defun b4f " source))
            (with-temp-file el-file (insert source))
            (load el-file nil t))
          (should (equal (funcall 'b4f 4) 5))
          (should (equal (funcall 'b4g) 3))
          (should (equal (funcall 'b4y) 4))
          (should (equal (funcall 'b4k -2) 2))
          (should (equal (funcall 'b4w 4) 10)))
      (ignore-errors (delete-file el-file))
      (delete-file as-file))))

(ert-deftest tl-aldor-builtin-falls-back ()
  "A built-in failure retries `-Fabn' and records why."
  (skip-unless (tl-aldor-available-p))
  (let ((as-file (tl-aldor-builtin-test--write
                  tl-aldor-builtin-test--source)))
    (unwind-protect
        (cl-letf (((symbol-function 'tl-aldor--lower-builtin-file)
                   (lambda (&rest _) (error "forced built-in failure"))))
          (let ((source (tl-aldor-compile-file
                         as-file :parser 'builtin :library "fricas")))
            (should (string-match-p "(defun b4f " source))
            (should (string-match-p "forced built-in failure"
                                    tl-aldor--last-fallback-reason))))
      (delete-file as-file))))

(ert-deftest tl-aldor-builtin-recovers-written-record-type ()
  "A written `Record' declaration is enough to lower a projection.
The scope pass splices the declaration, so the built-in path reaches
the same forms as `-Fabn' without an inferred type."
  (skip-unless (tl-aldor-available-p))
  (let ((as-file (tl-aldor-builtin-test--write
                  (concat "#include \"fricas\"\n"
                          "get(r: Record(a: Integer)): Integer == r.a;\n"))))
    (unwind-protect
        (should (equal (tl-aldor-builtin-test--builtin-forms as-file)
                       (tl-aldor-builtin-test--reference-forms as-file)))
      (delete-file as-file))))

(ert-deftest tl-aldor-builtin-lowers-categories-and-extends ()
  "Category defaults, `extend' and imports lower like the reference.
The fixture also exercises `#include \"fricas\"': both front ends read
the header's declarations before the program's own definitions."
  (skip-unless (tl-aldor-available-p))
  (let ((as-file (tl-aldor-builtin-test--write
                  (concat "#include \"fricas\"\n"
                          "import from Integer, Boolean;\n"
                          "define DCat: Category == with {\n"
                          "  val: Integer -> Integer;\n"
                          "  default val(n: Integer): Integer == n + 1;\n"
                          "}\n"
                          "ADom: DCat == add {\n"
                          "  val(n: Integer): Integer == n + n;\n"
                          "}\n"
                          "BDom: DCat == add { }\n"
                          "extend ADom: with { twice: Integer -> Integer } == add {\n"
                          "  twice(n: Integer): Integer == n + n;\n"
                          "}\n"
                          "g(): Integer == {\n"
                          "  import from ADom;\n"
                          "  val 3 + twice 4\n"
                          "};\n"
                          "h(): Integer == {\n"
                          "  import from BDom;\n"
                          "  val 3\n"
                          "};\n"))))
    (unwind-protect
        (should (equal (tl-aldor-builtin-test--builtin-forms as-file)
                       (tl-aldor-builtin-test--reference-forms as-file)))
      (delete-file as-file))))

(ert-deftest tl-aldor-builtin-lowers-a-chained-field-assignment ()
  "`r.a := r.b := v' writes both fields and yields V.
The inner assignment sits in expression position, so the expression
assign path must accept a Record field target as well as a variable."
  (skip-unless (tl-aldor-available-p))
  (let* ((as-file (tl-aldor-builtin-test--write
                   (concat "#include \"fricas\"\n"
                           "import from Integer;\n"
                           "mkR(): Record(a: Integer, b: Integer) == {\n"
                           "  r: Record(a: Integer, b: Integer) := [0, 0];\n"
                           "  r\n"
                           "};\n"
                           "chainF(r: Record(a: Integer, b: Integer)): Integer == {\n"
                           "  r.a := r.b := 5;\n"
                           "  r.a + r.b\n"
                           "};\n"
                           "chainA(): Integer == chainF(mkR());\n")))
         (el-file (concat (file-name-sans-extension as-file) ".el")))
    (unwind-protect
        (progn
          (should (equal (tl-aldor-builtin-test--builtin-forms as-file)
                         (tl-aldor-builtin-test--reference-forms as-file)))
          (let ((source (tl-aldor-compile-file
                         as-file :parser 'builtin :fallback nil
                         :library "fricas")))
            (should (null tl-aldor--last-fallback-reason))
            (with-temp-file el-file (insert source))
            (load el-file nil t))
          (should (equal (funcall 'chainA) 10)))
      (ignore-errors (delete-file el-file))
      (delete-file as-file))))

(defconst tl-aldor-builtin-test--aggregate-source
  (concat "#include \"fricas\"\n"
          "import from Integer, Boolean;\n"
          "recA(): Integer == {\n"
          "  local r: Record(a: Integer, b: Boolean) := [7, true];\n"
          "  r.a\n"
          "};\n"
          "uniA(): Boolean == {\n"
          "  local u: Union(i: Integer, b: Boolean) := [3];\n"
          "  u case i\n"
          "};\n")
  "A program whose bracket values are typed by their declarations.")

(ert-deftest tl-aldor-builtin-infers-aggregate-brackets ()
  "`[7, true]' and `[3]' lower as Record and Union constructions.
The scope pass types each bracket from its `local' declaration, matching
the reference compiler's type-directed lowering."
  (skip-unless (tl-aldor-available-p))
  (let* ((as-file (tl-aldor-builtin-test--write
                   tl-aldor-builtin-test--aggregate-source))
         (el-file (concat (file-name-sans-extension as-file) ".el")))
    (unwind-protect
        (progn
          (should (equal (tl-aldor-builtin-test--builtin-forms as-file)
                         (tl-aldor-builtin-test--reference-forms as-file)))
          (let ((source (tl-aldor-compile-file
                         as-file :parser 'builtin :fallback nil
                         :library "fricas")))
            (should (null tl-aldor--last-fallback-reason))
            (with-temp-file el-file (insert source))
            (load el-file nil t))
          (should (equal (funcall 'recA) 7))
          (should (eq (funcall 'uniA) t)))
      (ignore-errors (delete-file el-file))
      (delete-file as-file))))

(defconst tl-aldor-builtin-test--domain-source
  (concat "#include \"fricas\"\n"
          "import from Integer, Boolean;\n"
          "D: with { foo: Integer -> Integer } ==\n"
          "  add { foo(x: Integer): Integer == x + 1 };\n"
          "P(T: Type): with { id: T -> T } ==\n"
          "  add { id(x: T): T == x };\n"
          "domA(n: Integer): Integer == { import from D; foo n };\n"
          "domB(n: Integer): Integer ==\n"
          "  { import from P(Integer); id n };\n")
  "A program that imports a domain and a parameterized instance.")

(ert-deftest tl-aldor-builtin-resolves-imported-domains ()
  "`import from' a domain and a parameterized instance match `-Fabn'.
The built-in lowering instantiates `P(Integer)' once and calls its
mangled operation through the import."
  (skip-unless (tl-aldor-available-p))
  (let* ((as-file (tl-aldor-builtin-test--write
                   tl-aldor-builtin-test--domain-source))
         (el-file (concat (file-name-sans-extension as-file) ".el")))
    (unwind-protect
        (progn
          (should (equal (tl-aldor-builtin-test--builtin-forms as-file)
                         (tl-aldor-builtin-test--reference-forms as-file)))
          (let ((source (tl-aldor-compile-file
                         as-file :parser 'builtin :fallback nil
                         :library "fricas")))
            (should (null tl-aldor--last-fallback-reason))
            (with-temp-file el-file (insert source))
            (load el-file nil t))
          (should (equal (funcall 'domA 5) 6))
          (should (equal (funcall 'domB 9) 9)))
      (ignore-errors (delete-file el-file))
      (delete-file as-file))))

(ert-deftest tl-aldor-builtin-lowers-a-where-definition ()
  "A top-level `where' local becomes a Let around the function body."
  (skip-unless (tl-aldor-available-p))
  (let* ((as-file (tl-aldor-builtin-test--write
                   (concat "#include \"fricas\"\n"
                           "import from Integer;\n"
                           "whereF(x: Integer): Integer == g x\n"
                           "  where g(y: Integer): Integer == y + 1;\n")))
         (el-file (concat (file-name-sans-extension as-file) ".el")))
    (unwind-protect
        (progn
          (should (equal (tl-aldor-builtin-test--builtin-forms as-file)
                         (tl-aldor-builtin-test--reference-forms as-file)))
          (let ((source (tl-aldor-compile-file
                         as-file :parser 'builtin :fallback nil
                         :library "fricas")))
            (should (null tl-aldor--last-fallback-reason))
            (with-temp-file el-file (insert source))
            (load el-file nil t))
          (should (equal (funcall 'whereF 4) 5)))
      (ignore-errors (delete-file el-file))
      (delete-file as-file))))

(ert-deftest tl-aldor-builtin-recovers-a-local-type-alias ()
  "`R == Record(...)' resolves for a later declaration and projection.
The reference reader leaves the alias unresolved and emits a call the
emitter cannot run, so this pins the built-in execution instead."
  (skip-unless (tl-aldor-available-p))
  (let* ((as-file (tl-aldor-builtin-test--write
                   (concat "#include \"fricas\"\n"
                           "import from Integer;\n"
                           "aliasF(): Integer == {\n"
                           "  R == Record(a: Integer);\n"
                           "  r: R := [7];\n"
                           "  r.a\n"
                           "};\n")))
         (el-file (concat (file-name-sans-extension as-file) ".el")))
    (unwind-protect
        (progn
          (should (equal (tl-aldor-builtin-test--builtin-forms as-file)
                         '((define (aliasF)
                             (Let ((r (Record 7))) (Field r 0))))))
          (let ((source (tl-aldor-compile-file
                         as-file :parser 'builtin :fallback nil
                         :library "fricas")))
            (should (null tl-aldor--last-fallback-reason))
            (with-temp-file el-file (insert source))
            (load el-file nil t))
          (should (equal (funcall 'aliasF) 7)))
      (ignore-errors (delete-file el-file))
      (delete-file as-file))))

(ert-deftest tl-aldor-builtin-infers-local-lambda-application ()
  "A local lambda binding gets an arrow type from its written result.
The scope pass infers the type of the `+->' expression, so the built-in
path lowers and runs the application without falling back."
  (skip-unless (tl-aldor-available-p))
  (let* ((as-file (tl-aldor-builtin-test--write
                   (concat "#include \"fricas\"\n"
                           "g(): Integer == {\n"
                           "  f := (x: Integer): Integer +-> x + 1;\n"
                           "  f 2\n"
                           "};\n")))
         (el-file (concat (file-name-sans-extension as-file) ".el")))
    (unwind-protect
        (progn
          (should (equal (tl-aldor-builtin-test--builtin-forms as-file)
                         (tl-aldor-builtin-test--reference-forms as-file)))
          (let ((source (tl-aldor-compile-file
                         as-file :parser 'builtin :fallback nil
                         :library "fricas")))
            (should (null tl-aldor--last-fallback-reason))
            (with-temp-file el-file (insert source))
            (load el-file nil t))
          (should (equal (funcall 'g) 3)))
      (ignore-errors (delete-file el-file))
      (delete-file as-file))))

(ert-deftest tl-aldor-builtin-lowers-direct-domain-selections ()
  "Qualified and direct domain selections lower through the domain cell.
`(foo n)$D' and `k$D' are valid reference syntax and match `-Fabn'.
The direct `D.foo n' spelling is rejected by the reference reader, but
the built-in path still resolves it to `foo$D' instead of mistaking the
application argument for a selected member."
  (skip-unless (tl-aldor-available-p))
  (let ((qualified
         (tl-aldor-builtin-test--write
          (concat "#include \"fricas\"\n"
                  "import from Integer;\n"
                  "D: with { foo: Integer -> Integer; k: Integer } == add {\n"
                  "  foo(x: Integer): Integer == x + 1;\n"
                  "  k: Integer == 4;\n"
                  "};\n"
                  "qualFoo(n: Integer): Integer == (foo n)$D;\n"
                  "qualK(): Integer == k$D;\n")))
        (direct
         (tl-aldor-builtin-test--write
          (concat "#include \"fricas\"\n"
                  "import from Integer;\n"
                  "D: with { foo: Integer -> Integer } == add {\n"
                  "  foo(x: Integer): Integer == x + 1;\n"
                  "};\n"
                  "callFoo(n: Integer): Integer == D.foo n;\n"))))
    (unwind-protect
        (progn
          (let ((forms (tl-aldor-builtin-test--builtin-forms qualified)))
            (should (equal forms
                           '((define (foo$d x) (+ x 1))
                             (define k$d 4)
                             (define (qualFoo n) (foo$d n))
                             (define (qualK) k$d))))
            (should (equal forms
                           (tl-aldor-builtin-test--reference-forms
                            qualified))))
          (should (equal (tl-aldor-builtin-test--builtin-forms direct)
                         '((define (foo$d x) (+ x 1))
                           (define (callFoo n) (foo$d n))))))
      (delete-file qualified)
      (delete-file direct))))

(ert-deftest tl-aldor-builtin-reports-unresolved-name-position ()
  "An unknown name is refused with its file position and left uninterned.
Both a bare identifier and an application report the same source
position, and the message names the missing symbol instead of guessing
a binding."
  (let ((bodies '("g(): Integer == missing;"
                  "h(): Integer == missing 2;")))
    (dolist (body bodies)
      (let ((as-file
             (tl-aldor-builtin-test--write
              (concat "#include \"fricas\"\n" body "\n"))))
        (unwind-protect
            (let ((message
                   (condition-case err
                       (progn
                         (tl-aldor-compile-file
                          as-file :parser 'builtin :fallback nil
                          :library "fricas")
                         nil)
                     (termlisp-aldor-error
                      (error-message-string err)))))
              (should message)
              (should (string-match-p "inferred syme type" message))
              (should (string-match-p "|missing|" message))
              (should (string-match-p (regexp-quote as-file) message))
              (should (string-match-p ":2:16" message)))
          (delete-file as-file))))))

(ert-deftest tl-aldor-builtin-refuses-untyped-application ()
  "An application whose head has no recoverable type is refused.
Nothing is guessed silently: with `:fallback t' the reference compiler
runs instead and records the reason."
  (skip-unless (tl-aldor-available-p))
  (let ((as-file (tl-aldor-builtin-test--write
                  (concat "#include \"fricas\"\n"
                          "g(): Integer == foo 2;\n"))))
    (unwind-protect
        (progn
          (let ((message
                 (condition-case err
                     (progn
                       (tl-aldor-compile-file
                        as-file :parser 'builtin :fallback nil
                        :library "fricas")
                       nil)
                   (termlisp-aldor-error (error-message-string err)))))
            (should message)
            (should (string-match-p "inferred syme type" message))
            (should (string-match-p "|foo|" message)))
          ;; With fallback the reference compiler runs and also rejects
          ;; the undefined name, but the recorded reason is the
          ;; built-in refusal.
          (should-error (tl-aldor-compile-file
                         as-file :parser 'builtin :library "fricas")
                        :type 'termlisp-aldor-error)
          (should (string-match-p "inferred syme type"
                                  tl-aldor--last-fallback-reason)))
      (delete-file as-file))))

(ert-deftest tl-aldor-builtin-refuses-unknown-parser ()
  "An unrecognised `:parser' value fails before touching the filesystem."
  (should-error (tl-aldor-compile-file "missing.as" :parser 'other)
                :type 'termlisp-aldor-error))

(provide 'aldor-builtin-test)
;;; aldor-builtin-test.el ends here
