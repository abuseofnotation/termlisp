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
;; (a pile marker), `predoc'/`postdoc' (a `+++' or `++' documentation
;; line), `blank' (an unescaped `?') and `eof'.  Every token carries
;; its start and end positions.  The lexer follows the reference
;; scanner in the Aldor sources:
;;
;; - `_' is the escape character; `_if' is the identifier `if', and
;;   inside a string `a_b' is the two characters `ab'.
;; - `0' and `1' are predefined identifiers, not integer literals;
;;   every other decimal group is a `LitInteger' in the parser.
;; - `--' starts a line comment and `++' a documentation comment;
;;   `+++' marks a pre-document and `++' a post-document.
;; - A `#...' line at column zero is a system command.  Includes and
;;   conditionals are already gone by this point; the other directives
;;   are skipped, except that `#pile' and `#endpile' become `sys'
;;   tokens for the layout pass.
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

(defvar tl-aldor-lexer--escaped nil
  "Non-nil when the scanner's current character was reached by a `_'.
The reference `scIsEscaped' flag has the same meaning: `_foo' is an
identifier, `_2' is the identifier `2', and an escaped character inside
a string is literal.")

(defvar tl-aldor-lexer--float-state 'any
  "Which float forms the scanner may accept next.
The reference `scFloatState' has these values: `any' (`AnyFloat'),
`no-pre-dot' (`NoPreDotFloat') and `no-dot' (`NoDotFloat').  A line
break resets it to `any'.")

;;; Tokens

(cl-defstruct (tl-aldor-token (:constructor tl-aldor-token--make)
                              (:copier nil))
  "One lexical token of Aldor source."
  (kind 'eof :documentation "One of `id', `kw', `int', `float', `string', `op', `sys',
`predoc', `postdoc', `blank' or `eof'.")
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

;;; Whitespace, comments and escapes

(defun tl-aldor-lexer--space-p (char)
  "Return non-nil when CHAR is whitespace for the escape scanner.
This is C `isspace'; a `_' skips over these characters, while the token
scanner itself only skips spaces and tabs."
  (memq char '(?\s ?\t ?\n ?\v ?\f ?\r)))

(defun tl-aldor-lexer--blank-p (char)
  "Return non-nil when CHAR is a space or tab."
  (memq char '(?\s ?\t)))

(defun tl-aldor-lexer--advance (source)
  "Advance SOURCE one character, absorbing `_' escapes.
This mirrors the reference `scAdvance'/`scAdvance1': after moving, a
`_' and any whitespace after it are consumed.  A `_' followed by
another character marks that character escaped; a `_' followed only by
whitespace is a line continuation and leaves the scan unescaped.  A
second `_' after the whitespace is consumed in turn.  Crossing a line
resets the float state, as the reference `scStartLine' does."
  (let ((line (tl-source-line source)))
    (tl-source-advance source)
    (let ((escaped nil)
          (again t))
      (while again
        (if (or (tl-source-eof-p source)
                (not (eq (tl-source-peek source) ?_)))
            (setq again nil)
          (tl-source-advance source)
          (if (and (not (tl-source-eof-p source))
                   (tl-aldor-lexer--space-p (tl-source-peek source)))
              (while (and (not (tl-source-eof-p source))
                          (tl-aldor-lexer--space-p (tl-source-peek source)))
                (tl-source-advance source))
            (setq escaped t
                  again nil))))
      (setq tl-aldor-lexer--escaped escaped))
    (unless (= (tl-source-line source) line)
      (setq tl-aldor-lexer--float-state 'any))))

(defun tl-aldor-lexer--directive-word (source)
  "Return the directive word on SOURCE's current line, or nil.
SOURCE must be at the `#' that starts the line."
  (let* ((string (tl-source-string source))
         (start (tl-source-index source))
         (end (or (string-search "\n" string start) (length string)))
         (line (substring string start end)))
    (when (string-match "\\`#[ \t]*\\([A-Za-z_]+\\)" line)
      (match-string 1 line))))

(defun tl-aldor-lexer--pile-directive-p (source)
  "Return non-nil when SOURCE is at a `#pile' or `#endpile' line."
  (and (eq (tl-source-peek source) ?#)
       (zerop (tl-source-column source))
       (member (tl-aldor-lexer--directive-word source) '("pile" "endpile"))))

(defun tl-aldor-lexer--directive-line (source)
  "Consume a system-command line at SOURCE and return its first word.
`#pile' and `#endpile' are not consumed here; they become tokens."
  (let ((begin (tl-source-index source)))
    (while (and (not (tl-source-eof-p source))
                (not (eq (tl-source-peek source) ?\n)))
      (tl-aldor-lexer--advance source))
    (when (and (not (tl-source-eof-p source))
               (eq (tl-source-peek source) ?\n))
      (tl-aldor-lexer--advance source)
      (setq tl-aldor-lexer--line-start t))
    (let* ((text (tl-source-slice source begin (tl-source-index source)))
           (word (car (split-string text "[ \t\n]+" t))))
      word)))

(defun tl-aldor-lexer--pile-token (source)
  "Consume the pile directive at SOURCE and return its `sys' token."
  (let ((start (tl-source-point source))
        (begin (tl-source-index source)))
    (while (and (not (tl-source-eof-p source))
                (not (eq (tl-source-peek source) ?\n)))
      (tl-aldor-lexer--advance source))
    (when (and (not (tl-source-eof-p source))
               (eq (tl-source-peek source) ?\n))
      (tl-aldor-lexer--advance source)
      (setq tl-aldor-lexer--line-start t))
    (let* ((text (string-trim
                  (tl-source-slice source begin (tl-source-index source))))
           (word (if (string-match "\\`#[ \t]*\\([A-Za-z_]+\\)" text)
                     (concat "#" (match-string 1 text))
                   text)))
      (tl-aldor-token--make :kind 'sys :text word :start start
                            :end (tl-source-point source)))))

(defun tl-aldor-lexer--skip-space (source)
  "Advance SOURCE past blanks, newlines, comments and other directives.
`tl-aldor-lexer--advance' handles any `_' escape, so a `_' after a blank
or newline continues the line as the reference scanner does.  A `_' at
the very start of the input is not reached by an advance and is left
for the token scanner, which refuses it."
  (let ((done nil))
    (while (not done)
      (let ((char (tl-source-peek source)))
        (cond
         ((null char) (setq done t))
         ((eq char ?\n)
          (setq tl-aldor-lexer--line-start t)
          (tl-aldor-lexer--advance source))
         ((tl-aldor-lexer--blank-p char)
          (tl-aldor-lexer--advance source))
         ((and (eq char ?-) (eq (tl-source-peek source 1) ?-))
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
  "Scan an identifier at SOURCE, whose first character follows START.
The reference word scanner adds a character while it is alphanumeric,
`%', `!' or `?', or while the scanner reached it through a `_' escape.
An escaped character therefore joins the word, including after the
whitespace a line-continuing `_' skips."
  (let ((chars nil)
        (first-escaped tl-aldor-lexer--escaped)
        (done nil))
    (while (not done)
      (let ((char (tl-source-peek source)))
        (cond
         ((null char) (setq done t))
         ((or tl-aldor-lexer--escaped
              (tl-aldor-lexer--word-char-p char))
          (push char chars)
          (tl-aldor-lexer--advance source))
         (t (setq done t)))))
    (let* ((text (apply #'string (nreverse chars)))
           (kind (cond
                  ((string-empty-p text)
                   (tl-source-error source "empty identifier"))
                  ;; An unescaped word that starts with `?' is the
                  ;; blank token, which has no grammar rule.
                  ((and (not first-escaped) (eq (aref text 0) ??)) 'blank)
                  ((or first-escaped
                       (not (gethash text tl-aldor-lexer--keyword-table)))
                   'id)
                  (t 'kw))))
      (tl-aldor-token--make :kind kind :text text :start start
                            :end (tl-source-point source)))))

(defun tl-aldor-lexer--number (source start)
  "Scan a number at SOURCE starting after position START.
This follows the reference `scanNumber': `RRrWW.FFeSXX', with the
radix validated first, `0' and `1' singled out as identifiers, and a
dot refused when the current float state is `no-dot'."
  (let ((chars nil)
        (nd 0)
        (radix nil)
        (point nil)
        (exponent nil)
        (whole-digit nil))
    (cl-labels ((peek (&optional offset) (tl-source-peek source offset))
                (digit-p (&optional char)
                  (tl-aldor-lexer--digit-p (or char (peek))))
                (take ()
                  (push (tl-source-peek source) chars)
                  (tl-aldor-lexer--advance source))
                (make-token (floatp)
                  (let ((text (apply #'string (nreverse chars))))
                    (if (and (not floatp) (= nd 1) whole-digit
                             (memq whole-digit '(?0 ?1)))
                        ;; `0' and `1' are identifiers; their name is
                        ;; the digit alone even when a radix covers it.
                        (tl-aldor-token--make
                         :kind 'id :text (string whole-digit) :start start
                         :end (tl-source-point source))
                      (tl-aldor-token--make
                       :kind (if floatp 'float 'int) :text text
                       :start start :end (tl-source-point source))))))
      ;; Whole part: at least one decimal digit.
      (while (digit-p)
        (unless whole-digit (setq whole-digit (peek)))
        (take)
        (setq nd (1+ nd)))
      (when (eq (peek) ?r)
        (let ((rad (string-to-number
                    (apply #'string (nreverse (copy-sequence chars))))))
          (when (or (< rad 2) (> rad 36))
            (tl-source-error source "invalid radix %d" rad))
          (take) ; the `r'
          (let ((next (peek)))
            (unless (or (digit-p next)
                        (tl-aldor-lexer--upper-p next)
                        (eq next ?.))
              (tl-source-error source "digit expected after radix")))
          (setq radix t
                nd 0
                whole-digit nil)
          (while (or (digit-p) (tl-aldor-lexer--upper-p (peek)))
            (unless whole-digit (setq whole-digit (peek)))
            (take)
            (setq nd (1+ nd)))))
      (let ((haspoint (eq (peek) ?.)))
        (if (and haspoint
                 (or (eq tl-aldor-lexer--float-state 'no-dot)
                     (eq (peek 1) ?.)))
            ;; A `no-dot' state or a following dot leaves the point to
            ;; the next token, as the reference does.
            (progn
              (when (zerop nd)
                (tl-source-error source "digit expected"))
              (make-token nil))
          (progn
            (when haspoint
              (take) ; the point
              (while (or (digit-p)
                         (and radix (tl-aldor-lexer--upper-p (peek))))
                (take)
                (setq nd (1+ nd)))
              (when (zerop nd)
                (tl-source-error source "digit expected"))
              (setq point t))
            (when (memq (peek) '(?e ?E))
              (take)
              (when (memq (peek) '(?+ ?-))
                (take))
              (unless (digit-p)
                (tl-source-error source "digit expected in exponent"))
              (while (digit-p)
                (take))
              (setq exponent t))
            (make-token (or point exponent))))))))

(defun tl-aldor-lexer--string (source start)
  "Scan a string literal at SOURCE starting after position START."
  (tl-aldor-lexer--advance source) ; opening quote
  (let ((chars nil)
        (done nil))
    (while (not done)
      (let ((char (tl-source-peek source)))
        (cond
         ((null char)
          (tl-source-error source "unterminated string literal"))
         ((and (not tl-aldor-lexer--escaped) (eq char ?\n))
          (tl-source-error source "newline in string literal"))
         ((and (not tl-aldor-lexer--escaped) (eq char ?\"))
          (tl-aldor-lexer--advance source)
          (setq done t))
         (t
          (push char chars)
          (tl-aldor-lexer--advance source)))))
    (tl-aldor-token--make :kind 'string
                          :text (apply #'string (nreverse chars))
                          :start start
                          :end (tl-source-point source))))

(defun tl-aldor-lexer--doc (source start)
  "Scan a documentation comment at SOURCE starting after START.
`+++' is a pre-document and `++' a post-document; the token's text is
the remainder of the line.  The reference scanner sets `scIsInComment',
so `_' is an ordinary character here and a line break still ends the
token."
  (let ((pre (eq (tl-source-peek source 2) ?+))
        (chars nil))
    (dotimes (_ (if pre 3 2))
      (tl-source-advance source))
    (while (let ((char (tl-source-peek source)))
             (and char (not (eq char ?\n))))
      (push (tl-source-peek source) chars)
      (tl-source-advance source))
    (tl-aldor-token--make :kind (if pre 'predoc 'postdoc)
                          :text (apply #'string (nreverse chars))
                          :start start
                          :end (tl-source-point source))))

(defun tl-aldor-lexer--operator (source start)
  "Scan an operator or punctuation token at SOURCE starting after START."
  (let ((matched nil)
        (rest tl-aldor-lexer--operators))
    (while (and (not matched) rest)
      (let* ((candidate (car rest))
             (text (tl-source-peek-string source (length candidate))))
        (when (and text (string= text candidate))
          (setq matched candidate)))
      (setq rest (cdr rest)))
    (unless matched
      (tl-source-error source "unexpected character `%c'"
                       (or (tl-source-peek source) ??)))
    (dotimes (_ (length matched))
      (tl-aldor-lexer--advance source))
    (tl-aldor-token--make :kind 'op :text matched :start start
                          :end (tl-source-point source))))

(defconst tl-aldor-lexer--closers '("]" "}" ")" "|]" "|}" "|)")
  "Token spellings after which a leading-dot float may not start.")

(defun tl-aldor-lexer--float-state-after (token)
  "Return the float state that follows TOKEN.
This mirrors the reference `floatCanFollow': a dot allows no dot in the
next number, while an identifier, integer, float, string or closer
allows no leading dot."
  (cond
   ((eq (tl-aldor-token-kind token) 'op)
    (cond
     ((equal (tl-aldor-token-text token) ".") 'no-dot)
     ((member (tl-aldor-token-text token) tl-aldor-lexer--closers)
      'no-pre-dot)
     (t 'any)))
   ((memq (tl-aldor-token-kind token) '(id int float string)) 'no-pre-dot)
   (t 'any)))

(defun tl-aldor-lexer--point (source)
  "Return SOURCE's position, adjusted for a current `_' escape.
The reference `scTokPos' subtracts one column when `scIsEscaped' is set,
so a token that begins or ends at an escaped character starts at the
escape character."
  (let ((point (tl-source-point source)))
    (if tl-aldor-lexer--escaped
        (list (nth 0 point) (nth 1 point) (max 0 (1- (nth 2 point))))
      point)))

(defun tl-aldor-lexer--token (source)
  "Return the next token of SOURCE and advance past it."
  (tl-aldor-lexer--skip-space source)
  (let* ((start (tl-aldor-lexer--point source))
         (line-start tl-aldor-lexer--line-start))
    (setq tl-aldor-lexer--line-start nil)
    (let ((token (cond
                ((tl-source-eof-p source)
                 (tl-aldor-token--make :kind 'eof :text ""
                                       :start (tl-source-point source)
                                       :end (tl-source-point source)))
                ((tl-aldor-lexer--pile-directive-p source)
                 (tl-aldor-lexer--pile-token source))
                ((or tl-aldor-lexer--escaped
                     (tl-aldor-lexer--word-start-p (tl-source-peek source)))
                 (tl-aldor-lexer--word source start))
                ((tl-aldor-lexer--digit-p (tl-source-peek source))
                 (tl-aldor-lexer--number source start))
                ((and (eq tl-aldor-lexer--float-state 'any)
                      (eq (tl-source-peek source) ?.)
                      (tl-aldor-lexer--digit-p (tl-source-peek source 1)))
                 (tl-aldor-lexer--number source start))
                ((and (eq (tl-source-peek source) ?+)
                      (eq (tl-source-peek source 1) ?+))
                 (tl-aldor-lexer--doc source start))
                ((eq (tl-source-peek source) ?\")
                 (tl-aldor-lexer--string source start))
                (t (tl-aldor-lexer--operator source start)))))
      (unless (eq (tl-aldor-token-kind token) 'eof)
        (setf (tl-aldor-token-end token) (tl-aldor-lexer--point source)))
      (setf (tl-aldor-token-line-start token) line-start)
      (setq tl-aldor-lexer--float-state
            (tl-aldor-lexer--float-state-after token))
      token)))

;;; Entry points

(defun tl-aldor-lexer--tokenize-source (source)
  "Tokenize the scanner SOURCE and return a vector ending in `eof'."
  (let ((tokens nil)
        (token nil))
    (setq tl-aldor-lexer--line-start nil
          tl-aldor-lexer--escaped nil
          tl-aldor-lexer--float-state 'any)
    (setq token (tl-aldor-lexer--token source))
    (push token tokens)
    (while (not (eq (tl-aldor-token-kind token) 'eof))
      (setq token (tl-aldor-lexer--token source))
      (push token tokens))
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
