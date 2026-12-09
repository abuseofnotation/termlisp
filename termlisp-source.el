;;; termlisp-source.el --- Source positions and string scanning -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; Front-end substrate shared by the readers and, later, by a parser
;; for Aldor source.
;;
;; A position is the list (FILE LINE COLUMN).  FILE is a string or nil,
;; LINE is 1-based and COLUMN is 0-based, matching `current-column' and
;; the srcpos annotation Aldor's ABN writer emits.  The reader prefixes
;; its messages with `LINE:COLUMN'; a scanner over a named file prefixes
;; them with `FILE:LINE:COLUMN'.
;;
;; A scanner is a mutable cursor over a string.  It owns the one piece
;; of bookkeeping every hand-written lexer needs -- the current index
;; and the line and column derived from it -- so each front end does not
;; grow its own copy.  The cursor only moves forward: `tl-source-advance'
;; is the single place that updates the position, and a newline is the
;; only character with more than one column's effect.
;;
;; Nothing here knows the grammar of any language.  Character classes
;; belong to the lexer that defines them; the scanner only exposes
;; peeking, matching and predicate-driven skipping.

;;; Code:

(require 'cl-lib)
(require 'termlisp-base)

;;; Positions

(defun tl-source-position (file line column)
  "Return the source position (FILE LINE COLUMN).
FILE may be nil.  LINE is 1-based and COLUMN is 0-based."
  (list file line column))

(defun tl-source-position-p (object)
  "Return non-nil when OBJECT has the shape of a source position."
  (and (consp object)
       (consp (cdr object))
       (consp (cddr object))
       (null (cdddr object))
       (let ((file (nth 0 object)))
         (and (or (null file) (stringp file))
              (integerp (nth 1 object))
              (integerp (nth 2 object))))))

(defun tl-source-position-file (position)
  "Return the file name of POSITION, or nil when it has none."
  (nth 0 position))

(defun tl-source-position-line (position)
  "Return the 1-based line number of POSITION."
  (nth 1 position))

(defun tl-source-position-column (position)
  "Return the 0-based column of POSITION."
  (nth 2 position))

(defun tl-source-position-string (position)
  "Return POSITION as `FILE:LINE:COLUMN', or `LINE:COLUMN' with no file."
  (let ((file (tl-source-position-file position))
        (line (tl-source-position-line position))
        (column (tl-source-position-column position)))
    (if file
        (format "%s:%d:%d" file line column)
      (format "%d:%d" line column))))

;;; Scanners

(cl-defstruct (tl-source (:constructor tl-source--make)
                         (:copier nil))
  "A forward-only cursor over a source string."
  (string "" :documentation "The text being scanned.")
  (file nil :documentation "File name reported in errors, or nil.")
  (index 0 :documentation "Index of the next character to read.")
  (line 1 :documentation "1-based line of the next character.")
  (column 0 :documentation "0-based column of the next character.")
  (line-origins nil
                :documentation "Vector of (FILE . LINE) for each line, or nil.
A preprocessor that splices included files together sets this so a
position still reports the file and line the text came from."))

(defun tl-source-from-string (string &optional file line-origins)
  "Return a scanner over STRING, reporting errors against FILE.
LINE-ORIGINS, when non-nil, is a vector of (FILE . LINE) pairs that
overrides the reported position for each line of STRING."
  (tl-source--make :string string :file file :line-origins line-origins))

(defun tl-source-from-file (file)
  "Return a scanner over the contents of FILE."
  (with-temp-buffer
    (insert-file-contents file)
    (tl-source-from-string (buffer-string) file)))

(defun tl-source-eof-p (source)
  "Return non-nil when SOURCE has no character left."
  (>= (tl-source-index source) (length (tl-source-string source))))

(defun tl-source-point (source)
  "Return SOURCE's current position as (FILE LINE COLUMN)."
  (let* ((origins (tl-source-line-origins source))
         (line (tl-source-line source))
         (origin (and origins
                      (>= line 1)
                      (<= line (length origins))
                      (aref origins (1- line)))))
    (if origin
        (tl-source-position (car origin) (cdr origin)
                            (tl-source-column source))
      (tl-source-position (tl-source-file source)
                          line
                          (tl-source-column source)))))

(defun tl-source-point-string (source)
  "Return SOURCE's current position as `FILE:LINE:COLUMN'."
  (tl-source-position-string (tl-source-point source)))

(defun tl-source-peek (source &optional offset)
  "Return the character OFFSET places ahead in SOURCE, or nil at the end.
An OFFSET of 0 (the default) is the next character to be read."
  (let ((index (+ (tl-source-index source) (or offset 0))))
    (and (>= index 0)
         (< index (length (tl-source-string source)))
         (aref (tl-source-string source) index))))

(defun tl-source-peek-string (source length)
  "Return the next LENGTH characters of SOURCE, or nil when fewer remain."
  (let* ((string (tl-source-string source))
         (start (tl-source-index source))
         (end (+ start length)))
    (and (<= end (length string))
         (substring string start end))))

(defun tl-source-slice (source start end)
  "Return the part of SOURCE's string between START and END.
START and END are absolute indices, not offsets from the cursor."
  (substring (tl-source-string source) start end))

(defun tl-source-advance (source &optional count)
  "Advance SOURCE by COUNT characters (one by default).
Return the last character consumed, or nil when SOURCE is already at
the end.  Advancing stops at the end rather than signalling."
  (let ((char nil))
    (dotimes (_ (or count 1))
      (unless (tl-source-eof-p source)
        (setq char (aref (tl-source-string source) (tl-source-index source)))
        (cl-incf (tl-source-index source))
        (cond
         ((eq char ?\n)
          (cl-incf (tl-source-line source))
          (setf (tl-source-column source) 0))
         ((eq char ?\t)
          ;; Tabs advance to the next multiple of eight, as the Aldor
          ;; scanner does; indentation then means the same thing with
          ;; tabs and with spaces.
          (setf (tl-source-column source)
                (+ (tl-source-column source)
                   (- 8 (% (tl-source-column source) 8)))))
         (t (cl-incf (tl-source-column source))))))
    char))

(defun tl-source-match (source text)
  "Advance SOURCE past TEXT and return non-nil when it starts with TEXT."
  (let ((next (tl-source-peek-string source (length text))))
    (when (and next (string= next text))
      (tl-source-advance source (length text))
      t)))

(defun tl-source-skip-while (source predicate)
  "Advance SOURCE while PREDICATE accepts the next character.
Return the number of characters skipped.  PREDICATE is called with the
character code and must not move the cursor."
  (let ((count 0))
    (while (and (not (tl-source-eof-p source))
                (funcall predicate (tl-source-peek source)))
      (tl-source-advance source)
      (cl-incf count))
    count))

(defun tl-source-skip-chars (source characters)
  "Advance SOURCE past any of CHARACTERS.
CHARACTERS is a string or a list of character codes; it is a literal
set, not the `skip-chars-forward' range syntax.  Return the number of
characters skipped."
  (let ((set (if (stringp characters)
                 (string-to-list characters)
               characters)))
    (tl-source-skip-while source (lambda (char) (memq char set)))))

(defun tl-source-error (source format-string &rest args)
  "Signal `termlisp-parse-error' at SOURCE's position.
FORMAT-STRING and ARGS are passed to `format'."
  (signal 'termlisp-parse-error
          (list (format "Parse error at %s: %s"
                        (tl-source-point-string source)
                        (apply #'format format-string args)))))

(provide 'termlisp-source)
;;; termlisp-source.el ends here
