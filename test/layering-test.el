;;; layering-test.el --- primitives answer data -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:

;; A builtin is the bottom of the tower: it receives forced values and
;; answers a value the language already has.  Functions are built one
;; layer up, in the prelude, where the reader, the typechecker and the
;; printer all see them.  These tests pin both halves of that boundary:
;; a primitive that answers a host function is reported where it happens,
;; and a value passed through unchanged stays untouched.

;;; Code:

(require 'ert)
(require 'termlisp)
(require 'test-support)

(ert-deftest tl-layering-builtin-host-function-is-named ()
  "A primitive answering a host function fails at the primitive."
  (let ((name 'tl-test-host-function))
    (unwind-protect
        (progn
          (puthash name (lambda (_args) (lambda (x) x)) tl-builtins)
          (let ((got (tl-test--render "(tl-test-host-function)" nil)))
            (should (string-prefix-p "ERR:" got))
            (should (string-match-p "returned a host function" got))
            (should (string-match-p "tl-test-host-function" got))))
      (remhash name tl-builtins))))

(ert-deftest tl-layering-passed-through-function-is-data ()
  "A language closure a primitive hands back unchanged is still a value.
`seq' answers its second argument; only the host function above is the
boundary crossing, so a closure that arrives from the language is not
mistaken for one."
  (should (equal (tl-test--render "(seq 1 (lambda (x) x))" nil)
                 "#<closure>")))

(ert-deftest tl-layering-primitives-do-not-build-functions ()
  "The primitive libraries contain no closure construction.
The rule is about where the term is written, so it is checked in the
source: a primitive that built a function would define semantics in
elisp, out of reach of the reader and the typechecker."
  (dolist (file '("termlisp-builtins.el" "termlisp-io.el"))
    (with-temp-buffer
      (insert-file-contents (expand-file-name file termlisp--directory))
      (dolist (ctor '("(tl-make-closure " "(tl-make-function " "(tl-make-partial "))
        (should-not (search-forward ctor nil t))))))

(provide 'layering-test)
;;; layering-test.el ends here
