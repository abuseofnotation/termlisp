;;; aldor-property-test.el --- deterministic property tests for the Aldor front end -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; Three properties that literal expectations cannot cover:
;; token spans point back into the source, re-tokenising the token
;; texts recovers the same stream, and arbitrary punctuation makes the
;; parser answer with a node or a positioned parse error instead of
;; crashing.  The generator is a fixed-seed LCG, so a failure is
;; reproducible.

;;; Code:

(require 'ert)
(require 'termlisp)
(require 'termlisp-aldor-lexer)
(require 'termlisp-aldor-parse)

(defconst tl-aldor-property-test--sources
  '("f(x: Integer): Integer == x + 1\n"
    "x: Integer == 1;\ny: Integer == 2;\n"
    "#pile\nf(): Integer == 1\ng(): Integer == 2\n"
    "x: Integer == [1, 2, 3].1;\n"
    "x: Boolean == not (a = b);\n"
    "#define N 3\nx: Integer == N;\n")
  "Token-roundtrip sources without strings, docs or escapes.")

(defun tl-aldor-property-test--line-starts (string)
  "Return the 0-based offsets at which each line of STRING starts."
  (let ((starts (list 0))
        (i 0))
    (while (< i (length string))
      (when (eq (aref string i) ?\n)
        (push (1+ i) starts))
      (setq i (1+ i)))
    (nreverse starts)))

(defun tl-aldor-property-test--tokens (string)
  "Return STRING's tokens as a list, without the final eof token."
  (butlast (append (tl-aldor-tokenize string "<p>") nil)))

(defun tl-aldor-property-test--join (tokens)
  "Join TOKENS with spaces, but start a new line after a system token."
  (let ((out nil)
        (previous nil))
    (dolist (token tokens)
      (when out
        (push (if (and previous
                       (eq (tl-aldor-token-kind previous) 'sys))
                  "\n" " ")
              out))
      (push (tl-aldor-token-text token) out)
      (setq previous token))
    (apply #'concat (nreverse out))))

(ert-deftest tl-aldor-property-token-spans-point-back ()
  "Every ordinary token's text is the source slice at its span."
  (dolist (source tl-aldor-property-test--sources)
    (let ((starts (tl-aldor-property-test--line-starts source)))
      (dolist (token (tl-aldor-property-test--tokens source))
        (when (memq (tl-aldor-token-kind token)
                    '(id int float op kw sys))
          (let* ((start (tl-aldor-token-start token))
                 (offset (+ (nth (1- (nth 1 start)) starts)
                            (nth 2 start)))
                 (text (tl-aldor-token-text token)))
            (should (equal (substring source offset (+ offset (length text)))
                           text))))))))

(ert-deftest tl-aldor-property-token-roundtrip ()
  "Joining the token texts and re-lexing yields the same token stream."
  (dolist (source tl-aldor-property-test--sources)
    (let* ((tokens (tl-aldor-property-test--tokens source))
           (joined (tl-aldor-property-test--join tokens))
           (again (tl-aldor-property-test--tokens joined)))
      (should (equal (mapcar (lambda (token)
                               (list (tl-aldor-token-kind token)
                                     (tl-aldor-token-text token)))
                             tokens)
                     (mapcar (lambda (token)
                               (list (tl-aldor-token-kind token)
                                     (tl-aldor-token-text token)))
                             again))))))

(ert-deftest tl-aldor-property-parse-is-idempotent ()
  "Parsing the same source twice yields the same public tree."
  (dolist (source tl-aldor-property-test--sources)
    (should (equal (tl-aldor-parse-sexpr (tl-aldor-parse-string source "<p>"))
                   (tl-aldor-parse-sexpr
                    (tl-aldor-parse-string source "<p>"))))))

(defun tl-aldor-property-test--lcg (state)
  "Advance the fixed LCG STATE and return (VALUE . NEW-STATE)."
  (let ((new (mod (+ (* state 1103515245) 12345) 2147483648)))
    (cons new new)))

(defun tl-aldor-property-test--random-source (state length)
  "Return (STRING . NEW-STATE) of LENGTH characters from STATE.
The alphabet is mostly punctuation, which stresses parsing without
making every sample trivially empty."
  (let ((alphabet "()[]{};,:+-*/<>|=~#?%!@._ abcxyz0123456789\n")
        (chars nil)
        (s state))
    (dotimes (_ length)
      (let ((step (tl-aldor-property-test--lcg s)))
        (setq s (cdr step))
        (push (aref alphabet (mod (car step) (length alphabet))) chars)))
    (cons (apply #'string (nreverse chars)) s)))

(ert-deftest tl-aldor-property-random-input-does-not-crash ()
  "Two hundred random samples parse or fail with `termlisp-parse-error'.
Any other condition signals a bug in the parser's trust boundary."
  (let ((state 20261211))
    (dotimes (_ 200)
      (let* ((generated (tl-aldor-property-test--random-source state 40))
             (source (car generated)))
        (setq state (cdr generated))
        (condition-case err
            (tl-aldor-parse-string source "<fuzz>")
          (termlisp-parse-error nil)
          (error
           (ert-fail (format "parser crashed on %S: %s"
                             source (error-message-string err)))))))))

(provide 'aldor-property-test)
;;; aldor-property-test.el ends here
