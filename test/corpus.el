;;; corpus.el --- Aldor corpus differential and lowering harness -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; Two corpus-wide checks live here, one per open track in TODO.md.
;;
;; B.4 compares `tl-aldor-parse-sexpr' with the tree `aldor -Fap'
;; writes for every file of the initial corpus.  A difference is
;; reported with its file, source position and the two subterms, so a
;; regression names the construct instead of only saying "not equal".
;;
;; C.5 runs the in-process pipeline over the same files: parse, macro
;; expansion, scope annotation, lowering and emission.  A refused file
;; is recorded by stage and position and the run continues; every file
;; that emits is then byte-compiled.  `make corpus' invokes
;; `tl-corpus-run' in batch.  A parse difference is a failure; a
;; lowering refusal is a reported limitation -- archives resolve the
;; remaining names -- so refusals do not make the target fail.

;;; Code:

(require 'cl-lib)
(require 'ert)
(require 'termlisp)
(require 'termlisp-aldor-parse)
(require 'termlisp-aldor-macro)
(require 'termlisp-aldor-scope)
(require 'aldor-parse-test)

(defcustom tl-corpus-root
  (or (getenv "TERMLISP_ALDOR_CORPUS")
      (expand-file-name "~/.local/src/aldor/aldor/lib/aldor/src"))
  "Directory holding the 88-file Aldor corpus.
Set `TERMLISP_ALDOR_CORPUS' to point the harness at another tree."
  :type 'directory
  :group 'termlisp)

(defun tl-corpus-files ()
  "Return the absolute names of the corpus sources, sorted."
  (sort (directory-files-recursively tl-corpus-root "\\.as\\'") #'string<))

(defun tl-corpus-available-p ()
  "Return non-nil when the corpus and the Aldor toolchain are present."
  (and (file-directory-p tl-corpus-root)
       (ignore-errors (tl-aldor-program-path) t)
       (file-directory-p (tl-aldor-fricas-algebra-dir))))

;;; Structural difference

(defun tl-corpus-first-difference (ours ref &optional path)
  "Return (PATH OURS REF) for the first structural difference.
PATH is the list of 1-based argument indices from the roots.  Nil means
the two trees are equal."
  (cond
   ((equal ours ref) nil)
   ((and (consp ours) (consp ref) (eq (car ours) (car ref)))
    (let ((n (max (length ours) (length ref)))
          (diff nil))
      (cl-loop for i from 1 below n
               until diff
               do (setq diff (tl-corpus-first-difference
                              (nth i ours) (nth i ref)
                              (append path (list i)))))
      diff))
   (t (list path ours ref))))

(defun tl-corpus--first-id-srcpos (node)
  "Return the first Id source position in NODE, or nil."
  (cond
   ((not (consp node)) nil)
   ((eq (car node) 'Id) (tl-abn-id-srcpos node))
   ((eq (car node) 'srcpos) nil)
   (t (cl-loop for child in (cdr node)
               thereis (tl-corpus--first-id-srcpos child)))))

(defun tl-corpus-position-at (tree path)
  "Return the source position in TREE nearest to PATH.
TREE is the annotated parse and PATH indexes the arguments as
`tl-corpus-first-difference' reports them."
  (let ((last nil))
    (cl-labels
        ((walk (node path)
           (when (and (consp node) (eq (car node) 'Id))
             (setq last (or (tl-abn-id-srcpos node) last)))
           (when (and path (consp node))
             (let ((index (car path)))
               (cl-loop for i from 1 below index
                        do (setq last (or (tl-corpus--first-id-srcpos
                                           (nth i node))
                                          last)))
               (walk (nth index node) (cdr path))))))
      (walk tree path)
      (or last (tl-corpus--first-id-srcpos tree)))))

;;; B.4: parse differential

(defun tl-corpus--fap-tree (file)
  "Return the `aldor -Fap' tree for FILE, or signal an error."
  (let* ((dir (make-temp-file "tl-corpus-ap-" t))
         (ap (expand-file-name "t.ap" dir)))
    (unwind-protect
        (let ((status (call-process (tl-aldor-program-path) nil nil nil
                                    (concat "-Fap=" ap) file)))
          (unless (and (eq status 0) (file-exists-p ap))
            (error "aldor -Fap failed for %s" file))
          (tl-aldor-parse-test--read-ap ap))
      (delete-directory dir t))))

(defun tl-corpus-parse-difference (file)
  "Return a plist describing the first difference for FILE, or nil.
The plist holds :file, :path, :position, :ours and :ref.  A file this
reader cannot parse is reported with :error instead, so one bad file
does not abort the corpus run."
  (let* ((rel (file-relative-name file tl-corpus-root)))
    (condition-case err
        (let* ((tree (tl-aldor-parse-file
                      file (list (tl-aldor-fricas-algebra-dir))))
               (ours (tl-aldor-parse-sexpr tree))
               (ref (tl-corpus--fap-tree file))
               (diff (tl-corpus-first-difference ours ref)))
          (when diff
            (list :file rel
                  :path (nth 0 diff)
                  :position (tl-corpus-position-at tree (nth 0 diff))
                  :ours (nth 1 diff)
                  :ref (nth 2 diff))))
      (error
       (list :file rel :error (error-message-string err))))))

(defun tl-corpus-parse-report ()
  "Return one plist per file that differs from `aldor -Fap' or fails to parse."
  (let (diffs)
    (dolist (file (tl-corpus-files))
      (let ((diff (tl-corpus-parse-difference file)))
        (when diff (push diff diffs))))
    (nreverse diffs)))

(defun tl-corpus--print-parse-difference (diff)
  "Print DIFF as a readable, single-file difference report."
  (if (plist-get diff :error)
      (princ (format "PARSE-ERROR %s: %s\n"
                     (plist-get diff :file)
                     (plist-get diff :error)))
    (let ((pos (plist-get diff :position)))
      (princ (format "DIFF %s%s (path %S)\n  ours: %S\n  ref:  %S\n"
                     (plist-get diff :file)
                     (if pos (format " at %s" (tl-source-position-string pos)) "")
                     (plist-get diff :path)
                     (plist-get diff :ours)
                     (plist-get diff :ref))))))

;;; C.5: lowering pipeline

(defun tl-corpus--dependency-message (dependency)
  "Return the refusal message for the type DEPENDENCY."
  (format "application of |%s|%s needs an inferred syme type"
          (car dependency)
          (if (cdr dependency)
              (format " at %s"
                      (tl-source-position-string (cdr dependency)))
            "")))

(defun tl-corpus-lower-file (file output-dir)
  "Lower and byte-compile FILE under OUTPUT-DIR.
Return a plist with :file, :stage and either :output or :error.  Each
pipeline stage is named before it runs, so a refusal reports the stage
that refused the file and the run can continue with the next one."
  (let ((rel (file-relative-name file tl-corpus-root))
        (stage 'parse)
        (tree nil) (source nil) (output nil))
    (condition-case err
        (progn
          (setq tree (tl-aldor-parse-file
                      file (list (tl-aldor-fricas-algebra-dir))))
          (setq stage 'macro)
          (setq tree (tl-aldor-macro-expand tree))
          (setq stage 'scope)
          (setq tree (tl-aldor-scope-annotate tree))
          (let ((dependency (tl-aldor--builtin-type-dependency tree)))
            (when dependency
              (error "%s" (tl-corpus--dependency-message dependency))))
          (setq stage 'lower)
          (setq source (tl-aldor-source
                        (tl-aldor-lower (tl-abn--make :tree tree))
                        (tl-aldor-scope-external-names)))
          (setq stage 'write)
          (setq output (expand-file-name
                        (concat (replace-regexp-in-string "[/\\]" "_" rel) ".el")
                        output-dir))
          (with-temp-file output (insert source))
          (setq stage 'byte-compile)
          (let ((inhibit-message t))
            (byte-compile-file output))
          (unless (file-exists-p (concat output "c"))
            (error "byte-compile produced no .elc"))
          (list :file rel :stage 'byte-compile :output output))
      (error
       (list :file rel :stage stage :error (error-message-string err))))))

(defun tl-corpus-lower-report (&optional output-dir)
  "Run the pipeline over the corpus and return a plist per file.
OUTPUT-DIR defaults to a fresh temporary directory that is left in
place so the accepted `.elc' files can be inspected."
  (let ((output-dir (or output-dir (make-temp-file "tl-corpus-el-" t))))
    (mapcar (lambda (file) (tl-corpus-lower-file file output-dir))
            (tl-corpus-files))))

(defun tl-corpus--print-lower-result (result)
  "Print one lowering RESULT, naming the refusing stage."
  (if (plist-get result :error)
      (princ (format "REFUSED %-32s %-12s %s\n"
                     (plist-get result :file)
                     (plist-get result :stage)
                     (plist-get result :error)))
    (princ (format "OK      %-32s -> %s\n"
                   (plist-get result :file)
                   (plist-get result :output)))))

;;; Entry points

(defun tl-corpus-run ()
  "Run the parse differential and lowering pipeline over the corpus.
Print one line per file and a summary.  Exit non-zero when the parse
differential reports a difference or a parse error.  Lowering refusals
are reported by stage and position but do not fail the target: the
names still missing come from `.ao' archives this front end does not
load."
  (unless (tl-corpus-available-p)
    (princ (format "Corpus unavailable: %s\n" tl-corpus-root))
    (kill-emacs 2))
  (let* ((files (tl-corpus-files))
         (diffs (tl-corpus-parse-report)))
    (princ (format "== parse differential (%d files) ==\n" (length files)))
    (dolist (diff diffs)
      (tl-corpus--print-parse-difference diff))
    (princ (format "parse: %d/%d match `aldor -Fap'\n"
                   (- (length files) (length diffs)) (length files)))
    (let* ((results (tl-corpus-lower-report))
           (refused (cl-remove-if-not (lambda (r) (plist-get r :error)) results))
           (accepted (- (length results) (length refused))))
      (princ (format "\n== in-process lowering (%d files) ==\n" (length results)))
      (dolist (result results)
        (tl-corpus--print-lower-result result))
      (princ (format "lower+emit+byte-compile: %d/%d accepted, %d refused\n"
                     accepted (length results) (length refused)))
      (kill-emacs (if diffs 1 0)))))

;;; Tests

(ert-deftest tl-corpus-difference-finds-the-first-index ()
  "The differential reports the first argument index that differs."
  (should-not (tl-corpus-first-difference '(A (B 1)) '(A (B 1))))
  (should (equal (tl-corpus-first-difference '(A (B 1)) '(A (C 1)))
                 '((1) (B 1) (C 1))))
  (should (equal (tl-corpus-first-difference '(A 1 (B 2)) '(A 1 (C 2)))
                 '((2) (B 2) (C 2))))
  (should (equal (tl-corpus-first-difference '(A) '(A 1))
                 '((1) nil 1))))

(ert-deftest tl-corpus-position-at-follows-the-path ()
  "The reported position comes from the annotated tree at the path."
  (let* ((id (tl-abn-id 'x '("a.as" 4 7)))
         (tree (list 'Sequence (list 'Declare id (list 'Id (list (cons 'name 'T)))))))
    (should (equal (tl-corpus-position-at tree '(1 1))
                   '("a.as" 4 7)))))

(ert-deftest tl-corpus-parse-error-does-not-abort-the-run ()
  "An unreadable file is reported as a difference-shaped plist.
The corpus runner must survive one bad file and keep going, so the
parse difference routine catches the reader's error and records it."
  (let* ((tl-corpus-root temporary-file-directory)
         (missing (expand-file-name "tl-corpus-does-not-exist.as"
                                    temporary-file-directory))
         (diff (tl-corpus-parse-difference missing)))
    (should (plist-get diff :error))
    (should (plist-get diff :file))))

(ert-deftest tl-corpus-parse-differential ()
  "Every corpus file parses to the tree `aldor -Fap' writes."
  (skip-unless (tl-corpus-available-p))
  (let ((diffs (tl-corpus-parse-report)))
    (when diffs
      (tl-corpus--print-parse-difference (car diffs)))
    (should-not diffs)))

(provide 'corpus)
;;; corpus.el ends here
