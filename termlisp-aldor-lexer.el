;;; termlisp-aldor-lexer.el --- Lexer for Aldor source -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; A hand-written lexer for the Aldor source language, built on the
;; forward-only `tl-source' cursor.  It is the lexical half of the
;; front end that will eventually replace the external `aldor' parser.
;;
;; The token kinds are `id', `kw' (an unescaped reserved word), `int',
;; `float', `string', `op' (a punctuation or operator spelling) and
;; `eof'.  Every token carries its start and end positions.  The lexer
;; follows the reference scanner in the Aldor sources:
;;
;; - `_' is the escape character; `_if' is the identifier `if', and
;;   inside a string `a_b' is the two characters `ab'.
;; - `0' and `1' are predefined identifiers, not integer literals;
;;   every other decimal group is a `LitInteger' in the parser.
;; - `--' starts a line comment and `++' a documentation comment.
;; - A `#...' line at column zero is a system command; `#include' is
;;   ignored here, while pile mode is not implemented yet.
;;
;; The lexer knows nothing about grammar or expression precedence.

;;; Code:

(require 'cl-lib)
(require 'termlisp-base)
(require 'termlisp-source)

;;; Tokens

(cl-defstruct (tl-aldor-token (:constructor tl-aldor-token--make)
                              (:copier nil))
  "One lexical token of Aldor source."
  (kind 'eof :documentation "One of `id', `kw', `int', `float', `string', `op' or `eof'.")
  (text "" :documentation "The token spelling; a string token holds its decoded contents.")
  (start nil :documentation "Source position of the token's first character.")
  (end nil :documentation "Source position just past the token's last character."))

(defconst tl-aldor-lexer--keywords
  '("add" "always" "and" "assert" "break" "but" "by" "case" "catch"
    "default" "define" "delay" "do" "else" "except" "exquo" "export"
    "extend" "finally" "fix" "for" "fluid" "free" "from" "generate"
    "goto" "has" "if" "import" "in" "inline" "is" "isnt" "iterate"
    "let" "local" "macro" "mod" "never" "not" "of" "or" "pretend"
    "quo" "ref" "rem" "repeat" "return" "rule" "select" "then" "throw"
    "to" "try" "where" "while" "with" "xfor" "xgenerate" "yield")
  "Reserved words that the lexer reports as `kw' tokens.")

(defconst tl-aldor-lexer--keyword-table
  (let ((table (make-hash-table :test #'equal)))
    (dolist (word tl-aldor-lexer--keywords table)
      (puthash word t table)))
  "Hash table of the reserved words, used for exact lookup.")

(defconst tl-aldor-lexer--operators
  '("+->*" "+->" "->*" "->" "==>" "**" ".." "==" ":=" ":*" "::" "=>"
    ">=" ">>" "<=" "<<" "<-" "^=" "~=" "/\\" "\\/" "+-" "[|" "{|"
    "(|" "|]" "|}" "|)" "||"
    "," ";" "$" "." "=" ">" "<" "^" "~" "+" "-" "*" "/" "\\" "@"
    "#" "&" ":" "'" "`" "[" "]" "{" "}" "(" ")" "|")
  "Operator and punctuation spellings, longest first.
The order matters: the lexer tries this list in order and takes the
first match, so a multi-character spelling must precede its prefixes.")

;;; Character classes

(defun tl-aldor-lexer--digit-p (char)
  "Return non-nil when CHAR is a decimal digit."
  (and char (>= char ?0) (<= char ?9)))

(defun tl-aldor-lexer--upper-p (char)
  "Return non-nil when CHAR is an upper-case ASCII letter."
  (and char (>= char ?A) (<= char ?Z)))

(defun tl-aldor-lexer--alpha-p (char)
  "Return non-nil when CHAR is an ASCII letter."
  (and char (or (and (>= char ?a) (<= char ?z))
                (and (>= char ?A) (<= char ?Z)))))

(defun tl-aldor-lexer--word-char-p (char)
  "Return non-nil when CHAR may continue an Aldor identifier."
  (and char
       (or (tl-aldor-lexer--alpha-p char)
           (tl-aldor-lexer--digit-p char)
           (memq char '(?% ?! ??)))))

(defun tl-aldor-lexer--word-start-p (char)
  "Return non-nil when CHAR may start an Aldor identifier."
  (and char
       (or (tl-aldor-lexer--alpha-p char)
           (memq char '(?% ??)))))

;;; Whitespace and comments

(defun tl-aldor-lexer--directive-line (source)
  "Consume a system-command line at SOURCE and return its first word.
Pile mode changes indentation into block structure, which this lexer
does not implement, so `#pile' and `#endpile' are refused here."
  (let ((start (tl-source-index source))
        (end (tl-source-index source)))
    (while (and (not (tl-source-eof-p source))
                (not (eq (tl-source-peek source) ?\n)))
      (tl-source-advance source)
      (setq end (tl-source-index source)))
    (when (and (not (tl-source-eof-p source))
               (eq (tl-source-peek source) ?\n))
      (tl-source-advance source))
    (let* ((text (tl-source-slice source start end))
           (word (car (split-string text "[ \t]+" t))))
      (when (member word '("#pile" "#endpile"))
        (tl-source-error source "%s is not supported yet" word))
      word)))

(defun tl-aldor-lexer--skip-space (source)
  "Advance SOURCE past whitespace, comments and include directives."
  (let ((done nil))
    (while (not done)
      (let ((char (tl-source-peek source)))
        (cond
         ((null char) (setq done t))
         ((memq char '(?\s ?\t ?\n ?\r ?\f)) (tl-source-advance source))
         ((and (eq char ?-) (eq (tl-source-peek source 1) ?-))
          (while (and (not (tl-source-eof-p source))
                      (not (eq (tl-source-peek source) ?\n)))
            (tl-source-advance source)))
         ((and (eq char ?+) (eq (tl-source-peek source 1) ?+))
          (while (and (not (tl-source-eof-p source))
                      (not (eq (tl-source-peek source) ?\n)))
            (tl-source-advance source)))
         ((and (eq char ?#) (zerop (tl-source-column source)))
          (tl-aldor-lexer--directive-line source))
         (t (setq done t)))))))

;;; Token scanners

(defun tl-aldor-lexer--word (source start)
  "Scan an identifier at SOURCE, whose first character follows START."
  (let ((chars nil)
        (escaped nil)
        (done nil))
    (while (not done)
      (let ((char (tl-source-peek source)))
        (cond
         ((null char) (setq done t))
         ((eq char ?_)
          (tl-source-advance source)
          (setq escaped t)
          (let ((next (tl-source-peek source)))
            (when next
              (push next chars)
              (tl-source-advance source))))
         ((tl-aldor-lexer--word-char-p char)
          (push char chars)
          (tl-source-advance source))
         (t (setq done t)))))
    (let* ((text (apply #'string (nreverse chars)))
           (kind (if (or escaped (not (gethash text tl-aldor-lexer--keyword-table)))
                     'id
                   'kw)))
      (when (string-empty-p text)
        (tl-source-error source "empty identifier"))
      (tl-aldor-token--make :kind kind :text text :start start
                            :end (tl-source-point source)))))

(defun tl-aldor-lexer--number (source start)
  "Scan a number at SOURCE starting after position START."
  (let ((begin (tl-source-index source))
        (exponent nil)
        (point nil))
    (while (tl-aldor-lexer--digit-p (tl-source-peek source))
      (tl-source-advance source))
    (when (and (eq (tl-source-peek source) ?r)
               (let ((next (tl-source-peek source 1)))
                 (or (tl-aldor-lexer--digit-p next)
                     (tl-aldor-lexer--upper-p next))))
      (tl-source-advance source)
      (while (let ((char (tl-source-peek source)))
               (and char (or (tl-aldor-lexer--digit-p char)
                             (tl-aldor-lexer--upper-p char))))
        (tl-source-advance source)))
    (when (and (eq (tl-source-peek source) ?.)
               (not (eq (tl-source-peek source 1) ?.)))
      (setq point t)
      (tl-source-advance source)
      (while (tl-aldor-lexer--digit-p (tl-source-peek source))
        (tl-source-advance source)))
    (when (memq (tl-source-peek source) '(?e ?E))
      (let ((next (tl-source-peek source 1)))
        (when (or (tl-aldor-lexer--digit-p next)
                  (and (memq next '(?+ ?-))
                       (tl-aldor-lexer--digit-p (tl-source-peek source 2))))
          (setq exponent t)
          (tl-source-advance source)
          (when (memq (tl-source-peek source) '(?+ ?-))
            (tl-source-advance source))
          (while (tl-aldor-lexer--digit-p (tl-source-peek source))
            (tl-source-advance source)))))
    (let* ((text (tl-source-slice source begin (tl-source-index source)))
           (kind (cond ((member text '("0" "1")) 'id)
                       ((or point exponent) 'float)
                       (t 'int))))
      (tl-aldor-token--make :kind kind :text text :start start
                            :end (tl-source-point source)))))

(defun tl-aldor-lexer--string (source start)
  "Scan a string literal at SOURCE starting after position START."
  (tl-source-advance source) ; opening quote
  (let ((chars nil)
        (done nil))
    (while (not done)
      (let ((char (tl-source-peek source)))
        (cond
         ((null char) (tl-source-error source "unterminated string literal"))
         ((eq char ?\n) (tl-source-error source "newline in string literal"))
         ((eq char ?\")
          (tl-source-advance source)
          (setq done t))
         ((eq char ?_)
          (tl-source-advance source)
          (let ((next (tl-source-peek source)))
            (when next
              (push next chars)
              (tl-source-advance source))))
         (t (push char chars)
            (tl-source-advance source)))))
    (tl-aldor-token--make :kind 'string
                          :text (apply #'string (nreverse chars))
                          :start start
                          :end (tl-source-point source))))

(defun tl-aldor-lexer--operator (source start)
  "Scan an operator or punctuation token at SOURCE starting after START."
  (let ((matched nil)
        (rest tl-aldor-lexer--operators))
    (while (and (not matched) rest)
      (let ((candidate (car rest)))
        (when (tl-source-match source candidate)
          (setq matched candidate)))
      (setq rest (cdr rest)))
    (unless matched
      (tl-source-error source "unexpected character `%c'"
                       (or (tl-source-peek source) ??)))
    (tl-aldor-token--make :kind 'op :text matched :start start
                          :end (tl-source-point source))))

(defconst tl-aldor-lexer--closers '("]" "}" ")" "|]" "|}" "|)")
  "Token spellings after which a leading-dot float may not start.")

(defun tl-aldor-lexer--leading-dot-float-p (previous)
  "Return non-nil when a leading-dot float may follow PREVIOUS.
This mirrors the scanner's float state: after a dot, a closer, or a
value token, the next `.5' is a selection and an integer, not a float."
  (cond
   ((null previous) t)
   ((eq (tl-aldor-token-kind previous) 'op)
    (not (member (tl-aldor-token-text previous)
                 (cons "." tl-aldor-lexer--closers))))
   ((memq (tl-aldor-token-kind previous) '(id int float string)) nil)
   (t t)))

(defun tl-aldor-lexer--token (source &optional previous)
  "Return the next token of SOURCE and advance past it.
PREVIOUS is the last token read, used to resolve a leading-dot float."
  (tl-aldor-lexer--skip-space source)
  (let ((start (tl-source-point source)))
    (cond
     ((tl-source-eof-p source)
      (tl-aldor-token--make :kind 'eof :text "" :start start :end start))
     ((or (tl-aldor-lexer--word-start-p (tl-source-peek source))
          (and (eq (tl-source-peek source) ?_)
               (tl-aldor-lexer--word-char-p (tl-source-peek source 1))))
      (tl-aldor-lexer--word source start))
     ((tl-aldor-lexer--digit-p (tl-source-peek source))
      (tl-aldor-lexer--number source start))
     ((and (eq (tl-source-peek source) ?.)
           (tl-aldor-lexer--digit-p (tl-source-peek source 1))
           (tl-aldor-lexer--leading-dot-float-p previous))
      (tl-aldor-lexer--number source start))
     ((eq (tl-source-peek source) ?\")
      (tl-aldor-lexer--string source start))
     (t (tl-aldor-lexer--operator source start)))))

;;; Entry points

(defun tl-aldor-tokenize (string &optional file)
  "Tokenize STRING as Aldor source, reporting positions against FILE.
Return a vector of tokens whose last element is an `eof' token."
  (let ((source (tl-source-from-string string file))
        (tokens nil)
        (previous nil))
    (let ((token (tl-aldor-lexer--token source previous)))
      (push token tokens)
      (while (not (eq (tl-aldor-token-kind token) 'eof))
        (setq previous token)
        (setq token (tl-aldor-lexer--token source previous))
        (push token tokens)))
    (vconcat (nreverse tokens))))

(defun tl-aldor-tokenize-file (file)
  "Tokenize the Aldor source in FILE."
  (tl-aldor-tokenize
   (with-temp-buffer
     (insert-file-contents file)
     (buffer-string))
   file))

(provide 'termlisp-aldor-lexer)
;;; termlisp-aldor-lexer.el ends here
