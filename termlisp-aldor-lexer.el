;;; termlisp-aldor-lexer.el --- Lexer for Aldor source -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; A hand-written lexer for the Aldor source language, built on the
;; forward-only `tl-source' cursor.  It is the lexical half of the
;; front end that will eventually replace the external `aldor' parser.
;;
;; The token kinds are `id', `kw' (an unescaped reserved word), `int',
;; `float', `string', `op' (a punctuation or operator spelling), `sys'
;; (a pile marker), `blank' (an unescaped `?') and `eof'.  Every token
;; carries its start and end positions.  The lexer follows the
;; reference scanner in the Aldor sources:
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
(require 'termlisp-aldor-prep)

(defvar tl-aldor-lexer--line-start nil
  "Non-nil when the next token starts a new logical line.
A `_' at the end of a line escapes the newline, so the token after it
continues the current line and this flag stays nil.")

;;; Tokens

(cl-defstruct (tl-aldor-token (:constructor tl-aldor-token--make)
                              (:copier nil))
  "One lexical token of Aldor source."
  (kind 'eof :documentation "One of `id', `kw', `int', `float', `string', `op', `sys', `blank' or `eof'.")
  (text "" :documentation "The token spelling; a string token holds its decoded contents.")
  (start nil :documentation "Source position of the token's first character.")
  (end nil :documentation "Source position just past the token's last character.")
  (line-start nil
              :documentation "Non-nil when an unescaped newline precedes the token."))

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

(defun tl-aldor-lexer--directive-word (source)
  "Return the directive word on SOURCE's current line, or nil.
SOURCE must be at the `#' that starts the line."
  (let* ((string (tl-source-string source))
         (start (tl-source-index source))
         (end (or (string-search "\n" string start) (length string)))
         (line (substring string start end)))
    (when (string-match "\\`#\\([A-Za-z_]+\\)" line)
      (match-string 1 line))))

(defun tl-aldor-lexer--pile-directive-p (source)
  "Return non-nil when SOURCE is at a `#pile' or `#endpile' line."
  (and (eq (tl-source-peek source) ?#)
       (zerop (tl-source-column source))
       (member (tl-aldor-lexer--directive-word source) '("pile" "endpile"))))

(defun tl-aldor-lexer--directive-line (source)
  "Consume a system-command line at SOURCE and return its first word.
`#pile' and `#endpile' are not consumed here; they become tokens."
  (let ((start (tl-source-index source))
        (end (tl-source-index source)))
    (while (and (not (tl-source-eof-p source))
                (not (eq (tl-source-peek source) ?\n)))
      (tl-source-advance source)
      (setq end (tl-source-index source)))
    (when (and (not (tl-source-eof-p source))
               (eq (tl-source-peek source) ?\n))
      (tl-source-advance source)
      (setq tl-aldor-lexer--line-start t))
    (let* ((text (tl-source-slice source start end))
           (word (car (split-string text "[ \t]+" t))))
      word)))

(defun tl-aldor-lexer--pile-token (source)
  "Consume the pile directive at SOURCE and return its `sys' token."
  (let ((start (tl-source-point source))
        (begin (tl-source-index source)))
    (while (and (not (tl-source-eof-p source))
                (not (eq (tl-source-peek source) ?\n)))
      (tl-source-advance source))
    (when (and (not (tl-source-eof-p source))
               (eq (tl-source-peek source) ?\n))
      (tl-source-advance source)
      (setq tl-aldor-lexer--line-start t))
    (let* ((text (string-trim
                  (tl-source-slice source begin (tl-source-index source))))
           (word (car (split-string text "[ \t\n]+" t))))
      (tl-aldor-token--make :kind 'sys :text word :start start
                            :end (tl-source-point source)))))

(defun tl-aldor-lexer--space-p (char)
  "Return non-nil when CHAR is whitespace."
  (memq char '(?\s ?\t ?\n ?\r ?\f)))

(defun tl-aldor-lexer--skip-space (source)
  "Advance SOURCE past whitespace, comments and non-pile directives.
A `_' followed by whitespace continues the line, but only after some
earlier character: a `_' at the very start of the input is left for the
token scanner, which refuses it as the reference does."
  (let ((done nil))
    (while (not done)
      (let ((char (tl-source-peek source)))
        (cond
         ((null char) (setq done t))
         ((tl-aldor-lexer--space-p char)
          (when (eq char ?\n)
            (setq tl-aldor-lexer--line-start t))
          (tl-source-advance source))
         ((and (> (tl-source-index source) 0)
               (eq char ?_)
               (or (null (tl-source-peek source 1))
                   (tl-aldor-lexer--space-p (tl-source-peek source 1))))
          (tl-source-advance source)
          (while (tl-aldor-lexer--space-p (tl-source-peek source))
            (tl-source-advance source)))
         ((and (eq char ?-) (eq (tl-source-peek source 1) ?-))
          (while (and (not (tl-source-eof-p source))
                      (not (eq (tl-source-peek source) ?\n)))
            (tl-source-advance source)))
         ((and (eq char ?+) (eq (tl-source-peek source 1) ?+))
          (while (and (not (tl-source-eof-p source))
                      (not (eq (tl-source-peek source) ?\n)))
            (tl-source-advance source)))
         ((and (eq char ?#) (zerop (tl-source-column source)))
          (if (tl-aldor-lexer--pile-directive-p source)
              (setq done t)
            (tl-aldor-lexer--directive-line source)))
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
          (if (or (null (tl-source-peek source))
                  (tl-aldor-lexer--space-p (tl-source-peek source)))
              ;; An escaped newline continues the line but ends the
              ;; word: the next token starts after the skipped space.
              (progn
                (while (tl-aldor-lexer--space-p (tl-source-peek source))
                  (tl-source-advance source))
                (setq done t))
            (setq escaped t)
            (let ((next (tl-source-peek source)))
              (push next chars)
              (tl-source-advance source))))
         ((tl-aldor-lexer--word-char-p char)
          (push char chars)
          (tl-source-advance source))
         (t (setq done t)))))
    (let* ((text (apply #'string (nreverse chars)))
           (kind (cond
                  ;; An unescaped word that starts with `?' is the
                  ;; blank token, which has no grammar rule.
                  ((and (not escaped) (eq (aref text 0) ??)) 'blank)
                  ((or escaped
                       (not (gethash text tl-aldor-lexer--keyword-table)))
                   'id)
                  (t 'kw))))
      (when (string-empty-p text)
        (tl-source-error source "empty identifier"))
      (tl-aldor-token--make :kind kind :text text :start start
                            :end (tl-source-point source)))))

(defun tl-aldor-lexer--number (source start)
  "Scan a number at SOURCE starting after position START."
  (let ((begin (tl-source-index source))
        (radix nil)
        (exponent nil)
        (point nil))
    (while (tl-aldor-lexer--digit-p (tl-source-peek source))
      (tl-source-advance source))
    (when (and (eq (tl-source-peek source) ?r)
               (let ((next (tl-source-peek source 1)))
                 (or (tl-aldor-lexer--digit-p next)
                     (tl-aldor-lexer--upper-p next))))
      (setq radix t)
      (tl-source-advance source)
      (while (let ((char (tl-source-peek source)))
               (and char (or (tl-aldor-lexer--digit-p char)
                             (tl-aldor-lexer--upper-p char))))
        (tl-source-advance source)))
    (when (and (eq (tl-source-peek source) ?.)
               (not (eq (tl-source-peek source 1) ?.)))
      (setq point t)
      (tl-source-advance source)
      ;; A radix fraction may continue with upper-case digits, as in
      ;; `16r1.F'.
      (while (let ((char (tl-source-peek source)))
               (and char
                    (or (tl-aldor-lexer--digit-p char)
                        (and radix (tl-aldor-lexer--upper-p char)))))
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
           (whole (if radix
                      (substring text (1+ (string-search "r" text)))
                    text))
           ;; `0' and `1' are identifiers, even with a radix and even
           ;; when the radix is not ten; their name is the digit alone.
           (special (and (not point) (not exponent)
                         (member whole '("0" "1"))))
           (kind (cond (special 'id)
                       ((or point exponent) 'float)
                       (t 'int))))
      (tl-aldor-token--make :kind kind :text (if special whole text)
                            :start start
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
          (while (tl-aldor-lexer--space-p (tl-source-peek source))
            (tl-source-advance source))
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
  (let ((start (tl-source-point source))
        (line-start tl-aldor-lexer--line-start))
    (setq tl-aldor-lexer--line-start nil)
    (let ((token (cond
                ((tl-source-eof-p source)
                 (tl-aldor-token--make :kind 'eof :text ""
                                       :start (tl-source-point source)
                                       :end (tl-source-point source)))
                ((tl-aldor-lexer--pile-directive-p source)
                 (tl-aldor-lexer--pile-token source))
                ((or (tl-aldor-lexer--word-start-p (tl-source-peek source))
                     (and (eq (tl-source-peek source) ?_)
                          (not (null (tl-source-peek source 1)))
                          (not (tl-aldor-lexer--space-p
                                (tl-source-peek source 1)))))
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
      (setf (tl-aldor-token-line-start token) line-start)
      token)))

;;; Entry points

(defun tl-aldor-lexer--tokenize-source (source)
  "Tokenize the scanner SOURCE and return a vector ending in `eof'."
  (let ((tokens nil)
        (previous nil))
    (let ((token (tl-aldor-lexer--token source previous)))
      (push token tokens)
      (while (not (eq (tl-aldor-token-kind token) 'eof))
        (setq previous token)
        (setq token (tl-aldor-lexer--token source previous))
        (push token tokens)))
    (vconcat (nreverse tokens))))

(defun tl-aldor-tokenize (string &optional file)
  "Tokenize STRING as Aldor source, reporting positions against FILE.
Return a vector of tokens whose last element is an `eof' token."
  (tl-aldor-lexer--tokenize-source (tl-source-from-string string file)))

(defun tl-aldor-tokenize-lines (lines)
  "Tokenize LINES, a vector of (TEXT FILE LINE) triples.
The lines are joined so positions still name the file and line each
line came from."
  (let ((parts nil)
        (origins nil))
    (dotimes (index (length lines))
      (let* ((line (aref lines index))
             (text (nth 0 line)))
        (push text parts)
        (push (cons (nth 1 line) (nth 2 line)) origins)))
    (let ((source (tl-source-from-string
                   (mapconcat #'identity (nreverse parts) "\n")
                   (and (> (length lines) 0) (nth 1 (aref lines 0)))
                   (vconcat (nreverse origins)))))
      (tl-aldor-lexer--tokenize-source source))))

(defun tl-aldor-tokenize-file (file &optional include-dirs asserts)
  "Tokenize the Aldor source in FILE after preprocessing.
INCLUDE-DIRS and ASSERTS are passed to `tl-aldor-preprocess-file'."
  (tl-aldor-tokenize-lines
   (tl-aldor-preprocess-file file include-dirs asserts)))

(provide 'termlisp-aldor-lexer)
;;; termlisp-aldor-lexer.el ends here
