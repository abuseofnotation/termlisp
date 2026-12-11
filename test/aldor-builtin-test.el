;;; aldor-builtin-test.el --- tests for the in-process Aldor parser path -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; `tl-aldor-compile-file' normally shells out to `aldor -Fabn'.  With
;; `:parser 'builtin' it instead runs prep, lex, layout, parse, the
;; written-declaration scope pass and lower in process.  The parser
;; carries written types, not inferred syme types, so the path is
;; checked on macro-free programs whose lowering needs only a written
;; declaration; the reference compiler is the oracle for the lowered
;; forms, and `:fallback' covers the rest.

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
                (tl-aldor--macro-free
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

(ert-deftest tl-aldor-builtin-strips-macro-definitions ()
  "Macro nodes disappear from a sequence without disturbing its items.
This mirrors `macEx' removing compiled-away macros before `-Fabn'."
  (let* ((tree (tl-aldor-parse-string
                (concat "macro m == 1;\n"
                        "x: Integer == 2;\n"
                        "macro { n == 3; o == 4 };\n"
                        "y: Integer == 5;")
                "<t>"))
         (stripped (tl-aldor--macro-free tree)))
    (should (tl-abn-node-p stripped 'Sequence))
    (should (equal (mapcar #'car (cdr stripped))
                   '(Define Define)))))

(ert-deftest tl-aldor-builtin-lowering-matches-reference ()
  "The built-in path lowers a macro-free file to the same forms."
  (skip-unless (tl-aldor-available-p))
  (let ((as-file (tl-aldor-builtin-test--write
                  tl-aldor-builtin-test--source)))
    (unwind-protect
        (should (equal (tl-aldor-builtin-test--builtin-forms as-file)
                       (tl-aldor-builtin-test--reference-forms as-file)))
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

(ert-deftest tl-aldor-builtin-refuses-untyped-application ()
  "A local lambda binding has no written type in the parse tree.
The built-in path refuses the application by name; with `:fallback t'
the reference compiler runs instead and records the reason, so nothing
is guessed silently."
  (skip-unless (tl-aldor-available-p))
  (let ((as-file (tl-aldor-builtin-test--write
                  (concat "#include \"fricas\"\n"
                          "g(): Integer == {\n"
                          "  f := (x: Integer): Integer +-> x + 1;\n"
                          "  f 2\n"
                          "};\n"))))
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
            (should (string-match-p "|f|" message)))
          (let ((source (tl-aldor-compile-file
                         as-file :parser 'builtin :library "fricas")))
            (should (string-match-p "funcall" source))
            (should (string-match-p "inferred syme type"
                                    tl-aldor--last-fallback-reason))))
      (delete-file as-file))))

(ert-deftest tl-aldor-builtin-refuses-unknown-parser ()
  "An unrecognised `:parser' value fails before touching the filesystem."
  (should-error (tl-aldor-compile-file "missing.as" :parser 'other)
                :type 'termlisp-aldor-error))

(provide 'aldor-builtin-test)
;;; aldor-builtin-test.el ends here
