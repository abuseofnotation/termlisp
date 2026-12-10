;;; gates.el --- repeatable quality gates -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; The standing gates of the project, run together by `make gates'.
;; Each subcommand exits non-zero when its gate fails:
;;
;;   checkdoc    no new normalized checkdoc warnings against the base
;;               in test/checkdoc-baseline.txt
;;   parsecheck  the Emacs reader accepts every library file
;;   loaddefs    `loaddefs-generate' registers no dropped prefix
;;
;; The kind oracle stays an ERT test and is run by the Makefile, which
;; can select it by name.

;;; Code:

(require 'cl-lib)

(defconst tl-gates--root
  (file-name-directory
   (directory-file-name
    (file-name-directory (or load-file-name buffer-file-name))))
  "Directory holding the library sources.")

(defun tl-gates--sources ()
  "Return the absolute names of the library sources."
  (directory-files tl-gates--root t "\\`termlisp.*\\.el\\'"))

(defun tl-gates--fail (format-string &rest args)
  "Print a failing gate message from FORMAT-STRING and ARGS, then exit 1."
  (princ (apply #'format format-string args))
  (kill-emacs 1))

;;; checkdoc

(defun tl-gates--checkdoc-lines (buffer)
  "Return the normalized checkdoc warnings collected in BUFFER.
A warning line is `FILE:LINE: MESSAGE'; the line number is dropped so
moving code does not change the baseline, while a new message or a new
message in a new file still shows up."
  (with-current-buffer buffer
    (let (lines)
      (goto-char (point-min))
      (while (not (eobp))
        (let ((line (buffer-substring-no-properties
                     (line-beginning-position) (line-end-position))))
          (when (string-match "\\`\\([^:]+\\):[0-9]+: \\(.+\\)\\'" line)
            (push (concat (match-string 1 line) ": " (match-string 2 line))
                  lines)))
        (forward-line 1))
      (sort lines #'string<))))

(defun tl-gates-checkdoc ()
  "Fail when checkdoc reports a warning absent from the baseline."
  (let* ((root tl-gates--root)
         (emacs (expand-file-name invocation-name invocation-directory))
         (files (mapcar #'file-name-nondirectory (tl-gates--sources)))
         (errors (make-temp-file "tl-gates-checkdoc"))
         (baseline-file (expand-file-name "test/checkdoc-baseline.txt" root)))
    (unwind-protect
        (let ((status (apply #'call-process
                             emacs nil (list nil errors) nil
                             "-Q" "--batch" "-L" root
                             "-l" (expand-file-name "test/gates-checkdoc.el"
                                                    root)
                             files)))
          (let ((actual (with-temp-buffer
                          (insert-file-contents errors)
                          (tl-gates--checkdoc-lines (current-buffer))))
                (baseline (when (file-exists-p baseline-file)
                            (with-temp-buffer
                              (insert-file-contents baseline-file)
                              (split-string (buffer-string) "\n" t)))))
            (when (/= status 0)
              (princ "checkdoc: the checker failed:\n")
              (with-temp-buffer
                (insert-file-contents errors)
                (princ (buffer-string)))
              (kill-emacs 1))
            (let ((new (cl-set-difference actual baseline :test #'equal))
                  (gone (cl-set-difference baseline actual :test #'equal)))
              (when gone
                (princ (format "checkdoc: %d baseline warnings no longer fire;\n"
                               (length gone)))
                (princ "checkdoc: regenerate test/checkdoc-baseline.txt.\n"))
              (when new
                (tl-gates--fail
                 "checkdoc: %d new warning(s):\n%s"
                 (length new)
                 (mapconcat (lambda (line) (concat "  " line "\n")) new "")))
              (princ (format "checkdoc: %d baseline warning(s), none new\n"
                             (length actual))))))
      (delete-file errors))))

;;; parsecheck

(defun tl-gates-parsecheck ()
  "Fail when the Emacs reader cannot read a library file to its end."
  (let ((forms 0)
        (failures nil))
    (dolist (file (tl-gates--sources))
      (with-temp-buffer
        (insert-file-contents file)
        (goto-char (point-min))
        (condition-case err
            (while t
              (read (current-buffer))
              (setq forms (1+ forms)))
          (end-of-file nil)
          (error
           (push (format "%s: %s"
                         (file-name-nondirectory file)
                         (error-message-string err))
                 failures)))))
    (when failures
      (tl-gates--fail "parsecheck: the reader failed:\n%s"
                      (mapconcat (lambda (line) (concat "  " line "\n"))
                                 (nreverse failures) "")))
    (princ (format "parsecheck: %d forms in %d files\n"
                   forms (length (tl-gates--sources))))))

;;; loaddefs

(defun tl-gates-loaddefs ()
  "Fail when `loaddefs-generate' drops a prefix."
  (let* ((root tl-gates--root)
         (out (make-temp-file "tl-gates-autoloads" nil ".el"))
         (start (with-current-buffer (messages-buffer) (point-max))))
    (unwind-protect
        (progn
          (require 'loaddefs-gen)
          (loaddefs-generate root out)
          (with-current-buffer (messages-buffer)
            (save-excursion
              (goto-char start)
              (when (search-forward "Warning: Not registering prefix" nil t)
                (tl-gates--fail
                 "loaddefs: a prefix was dropped:\n%s"
                 (buffer-substring-no-properties
                  (line-beginning-position) (line-end-position))))))
          (princ "loaddefs: no dropped prefix\n"))
      (delete-file out))))

;;; Entry point

(when command-line-args-left
  (let ((command (car command-line-args-left)))
    (cond
     ((equal command "checkdoc") (tl-gates-checkdoc))
     ((equal command "parsecheck") (tl-gates-parsecheck))
     ((equal command "loaddefs") (tl-gates-loaddefs))
     (t (tl-gates--fail "gates: unknown subcommand `%s'\n" command)))))

(provide 'gates)
;;; gates.el ends here
