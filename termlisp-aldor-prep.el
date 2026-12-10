;;; termlisp-aldor-prep.el --- Include and conditional pass for Aldor -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; Before the lexer runs, Aldor source goes through the includer: a
;; line-oriented pass that expands `#include', drops the branches of
;; `#if' that are not active, tracks `#assert' properties and applies
;; `#line'.  This module performs that pass so a parser sees the same
;; text the reference compiler scans.
;;
;; The output is a vector of (TEXT FILE LINE) triples, one per surviving
;; source line.  `#pile' and `#endpile' survive as marker lines because
;; the lexer turns them into tokens; the other directives disappear.
;; Directives that the reference processes after scanning are handled
;; here too: an active `#error' is fatal, `#quit' signals
;; `termlisp-aldor-quit', `#library' and `#libraryDir' are recorded
;; (their archives are not loaded), and an unknown or empty directive
;; is ignored.  A file is included once; `#reinclude' repeats it.
;; Properties are shared by an inclusion tree, while conditional
;; nesting starts fresh in every included file, as in `include.c'.
;;
;; Include lookup mirrors the compiler: the directory of the including
;; file first, then the `#includeDir' directories, then the include
;; directories of the Aldor installation.

;;; Code:

(require 'cl-lib)
(require 'subr-x)
(require 'termlisp-base)

(define-error 'termlisp-aldor-quit "Aldor #quit")

(defcustom tl-aldor-source-include-directories nil
  "Extra directories searched for `#include' files.
The directory of the including file is always searched first, and the
Aldor installation's own include directory is searched last."
  :type '(repeat directory)
  :group 'termlisp)

(cl-defstruct (tl-aldor-prep-state (:constructor tl-aldor-prep-state--make)
                                   (:copier nil))
  "Mutable state of one preprocessing run."
  (lines nil :documentation "Reversed list of (TEXT FILE LINE) triples.")
  (asserts nil :documentation "Asserted property names, most recent first.")
  (include-dirs nil :documentation "Directories added by `#includeDir'.")
  (libraries nil :documentation "Libraries added by `#library', as (ID . FILE) pairs.")
  (library-dirs nil :documentation "Directories added by `#libraryDir'.")
  (included (make-hash-table :test #'equal)
            :documentation "Truenames of files already included."))

(defvar tl-aldor-prep--if-stack nil
  "Stack of conditional frames for the file being processed.
A frame is (ENCLOSING-ACTIVE BRANCH-ACTIVE TAKEN).")

;;; Include lookup

(defun tl-aldor-prep--installation-include-directories ()
  "Return the include directory of the Aldor installation, if any."
  (let* ((program (or (and (boundp 'tl-aldor-program) tl-aldor-program)
                      (executable-find "aldor")))
         (bin (and program (ignore-errors
                             (file-name-directory (file-truename program)))))
         (prefix (and bin (file-name-directory (directory-file-name bin))))
         (include (and prefix (expand-file-name "include" prefix))))
    (if (and include (file-directory-p include))
        (list include)
      nil)))

(defun tl-aldor-prep--directories (state dir)
  "Return the search path for STATE when the including file is in DIR."
  (append (list dir)
          (tl-aldor-prep-state-include-dirs state)
          tl-aldor-source-include-directories
          (tl-aldor-prep--installation-include-directories)))

(defun tl-aldor-prep--find-file (state name dir)
  "Find include NAME from DIR using STATE's search path."
  (let* ((directories (tl-aldor-prep--directories state dir))
         (candidates
          (cl-loop for directory in directories
                   append (list (expand-file-name name directory)
                                (expand-file-name (concat name ".as") directory)))))
    (cl-find-if #'file-readable-p candidates)))

;;; Conditional state

(defun tl-aldor-prep--active-p ()
  "Return non-nil when the current conditional branch is active."
  (let ((frame (car tl-aldor-prep--if-stack)))
    (if frame
        (and (nth 0 frame) (nth 1 frame))
      t)))

(defun tl-aldor-prep--asserted-p (state property)
  "Return non-nil when STATE has asserted PROPERTY."
  (member property (tl-aldor-prep-state-asserts state)))

(defun tl-aldor-prep--push-if (state property)
  "Open a conditional on PROPERTY in STATE."
  (let* ((enclosing (tl-aldor-prep--active-p))
         (value (and enclosing (tl-aldor-prep--asserted-p state property))))
    (push (list enclosing value value) tl-aldor-prep--if-stack)))

(defun tl-aldor-prep--elseif (state property)
  "Advance the innermost conditional of STATE with PROPERTY."
  (when tl-aldor-prep--if-stack
    (let* ((frame (car tl-aldor-prep--if-stack))
           (enclosing (nth 0 frame))
           (taken (nth 2 frame))
           (value (and enclosing
                       (not taken)
                       (tl-aldor-prep--asserted-p state property))))
      (setcar (cdr frame) value)
      (when value
        (setcar (cdr (cdr frame)) t)))))

(defun tl-aldor-prep--else ()
  "Advance the innermost conditional to its else branch."
  (when tl-aldor-prep--if-stack
    (let ((frame (car tl-aldor-prep--if-stack)))
      (setcar (cdr frame) (and (nth 0 frame) (not (nth 2 frame))))
      (setcar (cdr (cdr frame)) t))))

;;; Line handling

(defun tl-aldor-prep--read-lines (file)
  "Return the lines of FILE as a list, without line terminators."
  (with-temp-buffer
    (insert-file-contents file)
    (let ((text (buffer-string)))
      (setq text (string-remove-suffix "\n" text))
      (split-string text "\n" nil))))

(defun tl-aldor-prep--trim (text)
  "Return TEXT without leading and trailing whitespace."
  (string-trim text))

(defun tl-aldor-prep--quoted-name (text)
  "Return the first double-quoted name in TEXT, or nil."
  (when (string-match "\"\\([^\"]*\\)\"" text)
    (match-string 1 text)))

(defun tl-aldor-prep--directive (text)
  "Split TEXT, a `#' line, into (NAME . ARGUMENT).
Whitespace between the `#' and the name is allowed, as in the
reference `restIfCmd'."
  (if (string-match "\\`#[ \t]*\\([A-Za-z_]+\\)\\(.*\\)\\'" text)
      (cons (match-string 1 text) (match-string 2 text))
    (cons "" "")))

(defun tl-aldor-prep--scan-id (text)
  "Return (ID . TAIL) for the leading word of TEXT, or nil."
  (let ((text (string-trim-left text "[ \t]+")))
    (when (string-match "\\`\\([^ \t]+\\)\\(.*\\)\\'" text)
      (cons (match-string 1 text) (match-string 2 text)))))

(defun tl-aldor-prep--scan-quoted (text)
  "Return (NAME . TAIL) for the leading quoted name of TEXT, or nil."
  (let ((text (string-trim-left text "[ \t]+")))
    (when (string-match "\\`\"\\([^\"]*\\)\"\\(.*\\)\\'" text)
      (cons (match-string 1 text) (match-string 2 text)))))

(defun tl-aldor-prep--require-library (argument where)
  "Parse #library ARGUMENT at WHERE and return (ID . FILE)."
  (let ((id (tl-aldor-prep--scan-id argument))
        (file nil))
    (when id
      (setq file (tl-aldor-prep--scan-quoted (cdr id))))
    (unless (and id file)
      (error "Aldor #library needs an id and a quoted file at %s" where))
    (cons (car id) (car file))))

(defun tl-aldor-prep--require-library-dir (argument where)
  "Parse #libraryDir ARGUMENT at WHERE and return its directory."
  (let ((file (tl-aldor-prep--scan-quoted argument)))
    (unless file
      (error "Aldor #libraryDir needs a quoted directory at %s" where))
    (car file)))

(defun tl-aldor-prep--syscmd (state word argument where)
  "Handle the post-scan system command WORD with ARGUMENT in STATE.
This mirrors the commands `syscmd.c' processes after scanning.  WHERE
names the source position for diagnostics.  Return non-nil when WORD
is one of them; an unknown command is ignored here (the reference
warns about it and drops it) and an empty command is a no-op."
  (let ((active (tl-aldor-prep--active-p)))
    (cond
     ((equal word "") t)
     ((equal word "library")
      ;; `scmdProcessOrCheck' only validates and records a library when
      ;; the enclosing branch is active.
      (when active
        (push (tl-aldor-prep--require-library argument where)
              (tl-aldor-prep-state-libraries state)))
      t)
     ((equal word "libraryDir")
      (when active
        (push (tl-aldor-prep--require-library-dir argument where)
              (tl-aldor-prep-state-library-dirs state)))
      t)
     ((equal word "includeDir")
      ;; This normally never reaches here because the includer handles
      ;; it; validate the argument anyway, as `scmdProcess' does.
      (when active
        (tl-aldor-prep--require-library-dir argument where))
      t)
     ((equal word "error")
      (when active
        (error "Aldor #error at %s: %s" where
               (tl-aldor-prep--trim argument)))
      t)
     ((equal word "quit")
      (when active
        (signal 'termlisp-aldor-quit
                (list (format "Aldor #quit at %s" where))))
      t)
     ((equal word "int") t)
     (t nil))))

(defun tl-aldor-prep--emit (state text file line)
  "Record TEXT from FILE at LINE in STATE."
  (push (list text file line) (tl-aldor-prep-state-lines state)))

(defun tl-aldor-prep--include (state file)
  "Preprocess FILE into STATE, expanding its includes."
  (let* ((true (file-truename file))
         (included (tl-aldor-prep-state-included state)))
    (unless (gethash true included)
      (puthash true t included)
      (let ((lines (tl-aldor-prep--read-lines true))
            (dir (file-name-directory true))
            (name true)
            (line-no 0)
            (tl-aldor-prep--if-stack nil))
        (dolist (text lines)
          (setq line-no (1+ line-no))
          (setq text (string-remove-suffix "\r" text))
          (if (and (> (length text) 0) (eq (aref text 0) ?#))
              (let* ((directive (tl-aldor-prep--directive text))
                     (word (car directive))
                     (argument (cdr directive)))
                (cond
                 ((equal word "include")
                  (when (tl-aldor-prep--active-p)
                    (let ((found (tl-aldor-prep--find-file
                                  state (or (tl-aldor-prep--quoted-name argument)
                                            (tl-aldor-prep--trim argument))
                                  dir)))
                      (when found
                        (tl-aldor-prep--include state found)))))
                 ((equal word "reinclude")
                  (when (tl-aldor-prep--active-p)
                    (let ((found (tl-aldor-prep--find-file
                                  state (or (tl-aldor-prep--quoted-name argument)
                                            (tl-aldor-prep--trim argument))
                                  dir)))
                      (when found
                        (remhash (file-truename found) included)
                        (tl-aldor-prep--include state found)))))
                 ((equal word "includeDir")
                  (when (tl-aldor-prep--active-p)
                    (let ((directory (tl-aldor-prep--quoted-name argument)))
                      (when directory
                        (push (expand-file-name directory dir)
                              (tl-aldor-prep-state-include-dirs state))))))
                 ((equal word "assert")
                  (when (tl-aldor-prep--active-p)
                    (let ((property (tl-aldor-prep--trim argument)))
                      (unless (tl-aldor-prep--asserted-p state property)
                        (push property
                              (tl-aldor-prep-state-asserts state))))))
                 ((equal word "unassert")
                  (when (tl-aldor-prep--active-p)
                    (let ((property (tl-aldor-prep--trim argument)))
                      (setf (tl-aldor-prep-state-asserts state)
                            (delete property
                                    (tl-aldor-prep-state-asserts state))))))
                 ((equal word "if")
                  (tl-aldor-prep--push-if state
                                          (tl-aldor-prep--trim argument)))
                 ((equal word "elseif")
                  (tl-aldor-prep--elseif state
                                         (tl-aldor-prep--trim argument)))
                 ((equal word "else")
                  (tl-aldor-prep--else))
                 ((equal word "endif")
                  (when tl-aldor-prep--if-stack
                    (pop tl-aldor-prep--if-stack)))
                 ((equal word "line")
                  (when (tl-aldor-prep--active-p)
                    (when (string-match "\\([0-9]+\\)" argument)
                      (setq line-no (1- (string-to-number
                                         (match-string 1 argument))))
                      (let ((new-name (tl-aldor-prep--quoted-name argument)))
                        (when new-name
                          (setq name new-name))))))
                 ((member word '("pile" "endpile"))
                  (when (tl-aldor-prep--active-p)
                    (tl-aldor-prep--emit state text name line-no)))
                 (t (tl-aldor-prep--syscmd
                     state word argument
                     (format "%s:%d" (or name "<string>") line-no)))))
            (when (tl-aldor-prep--active-p)
              (tl-aldor-prep--emit state text name line-no))))))))

;;; Entry points

(defun tl-aldor-preprocess-file (file &optional include-dirs asserts)
  "Preprocess FILE and return a vector of (TEXT FILE LINE) triples.
INCLUDE-DIRS are searched after the including file's directory.
ASSERTS is a list of initially asserted properties."
  (let ((state (tl-aldor-prep-state--make
                :asserts (copy-sequence asserts)
                :include-dirs (copy-sequence include-dirs))))
    (tl-aldor-prep--include state (expand-file-name file))
    (vconcat (nreverse (tl-aldor-prep-state-lines state)))))

(defun tl-aldor-preprocess-string (string &optional file include-dirs asserts)
  "Preprocess STRING as if it were FILE.
INCLUDE-DIRS and ASSERTS are as in `tl-aldor-preprocess-file'."
  (let ((state (tl-aldor-prep-state--make
                :asserts (copy-sequence asserts)
                :include-dirs (copy-sequence include-dirs)))
        (tl-aldor-prep--if-stack nil)
        (line-no 0))
    (dolist (text (split-string (string-remove-suffix "\n" string) "\n" nil))
      (setq line-no (1+ line-no))
      (setq text (string-remove-suffix "\r" text))
      (if (and (> (length text) 0) (eq (aref text 0) ?#))
          (let* ((directive (tl-aldor-prep--directive text))
                 (word (car directive))
                 (argument (cdr directive)))
            (cond
             ((equal word "include")
              (when (tl-aldor-prep--active-p)
                (let ((found (tl-aldor-prep--find-file
                              state (or (tl-aldor-prep--quoted-name argument)
                                        (tl-aldor-prep--trim argument))
                              (or (and file (file-name-directory
                                             (expand-file-name file)))
                                  default-directory))))
                  (when found
                    (tl-aldor-prep--include state found)))))
             ((equal word "reinclude")
              (when (tl-aldor-prep--active-p)
                (let ((found (tl-aldor-prep--find-file
                              state (or (tl-aldor-prep--quoted-name argument)
                                        (tl-aldor-prep--trim argument))
                              (or (and file (file-name-directory
                                             (expand-file-name file)))
                                  default-directory))))
                  (when found
                    (remhash (file-truename found)
                             (tl-aldor-prep-state-included state))
                    (tl-aldor-prep--include state found)))))
             ((equal word "includeDir")
              (when (tl-aldor-prep--active-p)
                (let ((directory (tl-aldor-prep--quoted-name argument)))
                  (when directory
                    (push (expand-file-name
                           directory
                           (or (and file (file-name-directory
                                          (expand-file-name file)))
                               default-directory))
                          (tl-aldor-prep-state-include-dirs state))))))
             ((equal word "assert")
              (when (tl-aldor-prep--active-p)
                (let ((property (tl-aldor-prep--trim argument)))
                  (unless (tl-aldor-prep--asserted-p state property)
                    (push property (tl-aldor-prep-state-asserts state))))))
             ((equal word "unassert")
              (when (tl-aldor-prep--active-p)
                (setf (tl-aldor-prep-state-asserts state)
                      (delete (tl-aldor-prep--trim argument)
                              (tl-aldor-prep-state-asserts state)))))
             ((equal word "if")
              (tl-aldor-prep--push-if state (tl-aldor-prep--trim argument)))
             ((equal word "elseif")
              (tl-aldor-prep--elseif state (tl-aldor-prep--trim argument)))
             ((equal word "else")
              (tl-aldor-prep--else))
             ((equal word "endif")
              (when tl-aldor-prep--if-stack
                (pop tl-aldor-prep--if-stack)))
             ((equal word "line")
              (when (tl-aldor-prep--active-p)
                (when (string-match "\\([0-9]+\\)" argument)
                  (setq line-no (1- (string-to-number
                                     (match-string 1 argument)))))))
             ((member word '("pile" "endpile"))
              (when (tl-aldor-prep--active-p)
                (tl-aldor-prep--emit state text file line-no)))
             (t (tl-aldor-prep--syscmd
                 state word argument
                 (format "%s:%d" (or file "<string>") line-no)))))
        (when (tl-aldor-prep--active-p)
          (tl-aldor-prep--emit state text file line-no))))
    (vconcat (nreverse (tl-aldor-prep-state-lines state)))))

(provide 'termlisp-aldor-prep)
;;; termlisp-aldor-prep.el ends here
