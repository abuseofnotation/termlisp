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
;; `tl-corpus-run' in batch.
;;
;; B.5 also lowers the reference `aldor -Fabn' ABN of every file and
;; compares those forms with the built-in lowering.  Fresh generator
;; temporaries are renamed before the comparison, since their numeric
;; suffixes are allocation order, not meaning.  A file whose reference
;; lowering fails is reported separately and does not stop the run.
;; A parse difference is a failure; lowering refusals and lowering
;; differences are reported limitations -- archives and the reference
;; reader resolve the remaining cases -- so they do not make the target
;; fail.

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

;;; B.5: lowering differential

(defconst tl-corpus--fresh-name-regexp
  "\\`\\(%raised\\|%select\\|%walk\\|%gen\\|%ge\\|%gl\\|%st\\|%sgn\\|%str\\|%gi\\|%hi\\|%try\\|%pc\\)\\([0-9]+\\)\\'"
  "Names whose numeric suffix is a fresh-variable allocation order.
They are normalised before comparing two lowerings, because the two
front ends may number the same temporaries differently.")

(defun tl-corpus-normalize-fresh (form)
  "Return FORM with fresh generator temporaries renamed consistently.
Each distinct source name gets the next number in walk order, so two
lowerings that differ only in their fresh-variable counter compare
equal.  Top-level forms reset the numbering, so an unrelated form's
fresh names cannot shift the numbers seen by later forms."
  (let ((map (make-hash-table :test #'eq))
        (n 0))
    (cl-labels ((walk (x)
                  (cond
                   ((symbolp x)
                    (let ((name (symbol-name x)))
                      (if (string-match tl-corpus--fresh-name-regexp name)
                          (or (gethash x map)
                              (puthash x
                                       (intern (format "%s$%d"
                                                       (match-string 1 name)
                                                       (cl-incf n)))
                                       map))
                        x)))
                   ((consp x) (cons (walk (car x)) (walk (cdr x))))
                   (t x)))
                (reset ()
                  (setq map (make-hash-table :test #'eq)
                        n 0)))
      (if (and (consp form) (cl-every #'consp form))
          (mapcar (lambda (top)
                    (reset)
                    (walk top))
                  form)
        (walk form)))))

(defun tl-corpus--builtin-lowering (file)
  "Return the built-in lowering of FILE.
The caller owns the error handling; this is the same parse, macro,
scope and lower sequence `tl-corpus-lower-file' runs."
  (let ((tree (tl-aldor-scope-annotate
               (tl-aldor-macro-expand
                (tl-aldor-parse-file
                 file (list (tl-aldor-fricas-algebra-dir)))))))
    (tl-aldor-lower (tl-abn--make :tree tree))))

(defun tl-corpus--reference-lowering (file)
  "Return the lowering of FILE's reference `aldor -Fabn' ABN.
The corpus includes its own `#include \"aldor\"', so the reference
compiler is linked against the `aldor' library."
  (let ((abn (make-temp-file "tl-corpus-abn-" nil ".abn")))
    (unwind-protect
        (progn
          (tl-aldor--run-compiler file abn "aldor")
          (tl-aldor-lower-abn-file abn))
      (when (file-exists-p abn)
        (delete-file abn)))))

(defun tl-corpus-lowering-difference (file)
  "Return a plist describing the B.5 difference for FILE, or nil.
The plist holds either :error (with :stage `builtin' or `reference')
or the first :path, :ours and :ref of a normalised lowering
difference.  A reference failure is recorded rather than signalled,
so one unrepresentable ABN does not abort the corpus run."
  (let ((rel (file-relative-name file tl-corpus-root)))
    (condition-case err
        (let ((ours (tl-corpus--builtin-lowering file)))
          (condition-case ref-err
              (let* ((ref (tl-corpus--reference-lowering file))
                     (diff (tl-corpus-first-difference
                            (cons 'Sequence
                                  (tl-corpus-normalize-fresh ours))
                            (cons 'Sequence
                                  (tl-corpus-normalize-fresh ref)))))
                (when diff
                  (list :file rel
                        :path (nth 0 diff)
                        :ours (nth 1 diff)
                        :ref (nth 2 diff))))
            (error
             (list :file rel :stage 'reference
                   :error (error-message-string ref-err)))))
      (error
       (list :file rel :stage 'builtin
             :error (error-message-string err))))))

(defun tl-corpus-lowering-report ()
  "Return one B.5 plist per corpus file that differs or fails."
  (let (diffs)
    (dolist (file (tl-corpus-files))
      (let ((diff (tl-corpus-lowering-difference file)))
        (when diff (push diff diffs))))
    (nreverse diffs)))

(defconst tl-corpus--known-reference-lowering-differences
  '(("aldor_gloopd.as"
     . "the reference compiler rejects the `extend List(T)' `<<' declaration: T is not known to have OutputType or PrimitiveType (missing <<)")
    ("base/sal_iterable.as"
     . "the reference `aldor.as' fails with `No meaning for identifier Boolean', leaving `Generator' unresolved in sal_iterable.as")
    ("base/sal_syntax.as"
     . "the reference `aldor.as' fails with `No meaning for identifier Boolean' and then faults with a segmentation violation")
    ("lisp/sal_sexpr.as"
     . "the reference `aldorio.as' fails with `No meaning for identifier File' and `WriterManipulator'")
    ("util/sal_fname.as"
     . "the reference `aldorio.as' fails with `No meaning for identifier File' and `WriterManipulator'"))
  "Corpus lowering differences caused by the reference compiler, not by us.
Each entry is (FILE . REASON); the report names the reason so a new
difference is not mistaken for an accepted one.")

(defun tl-corpus--known-reference-difference (file)
  "Return the recorded reason for a reference-only lowering difference."
  (cdr (assoc file tl-corpus--known-reference-lowering-differences)))

(defun tl-corpus--print-lowering-difference (diff)
  "Print one B.5 DIFF with its stage, file and (when present) position."
  (cond
   ((plist-get diff :error)
    (princ (format "%s %s: %s%s\n"
                   (if (eq (plist-get diff :stage) 'reference)
                       "REFERENCE-ERROR" "BUILTIN-ERROR")
                   (plist-get diff :file)
                   (plist-get diff :error)
                   (let ((reason
                          (and (eq (plist-get diff :stage) 'reference)
                               (tl-corpus--known-reference-difference
                                (plist-get diff :file)))))
                     (if reason (format "\n  known: %s" reason) "")))))
   (t
    (let ((reason (tl-corpus--known-reference-difference
                   (plist-get diff :file))))
      (princ (format "LOWERDIFF %s (path %S)%s\n  ours: %S\n  ref:  %S\n"
                     (plist-get diff :file)
                     (plist-get diff :path)
                     (if reason (format "\n  known: %s" reason) "")
                     (plist-get diff :ours)
                     (plist-get diff :ref)))))))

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
      (let* ((lower-diffs (tl-corpus-lowering-report))
             (refused (cl-remove-if-not
                       (lambda (d) (plist-get d :error)) lower-diffs))
             (different (cl-remove-if
                         (lambda (d) (plist-get d :error)) lower-diffs)))
        (princ (format "\n== lowering differential (%d files) ==\n"
                       (length files)))
        (dolist (diff lower-diffs)
          (tl-corpus--print-lowering-difference diff))
        (princ (format "lowering: %d/%d match after fresh-name normalisation, %d differ, %d reference errors\n"
                       (- (length files) (length lower-diffs))
                       (length files)
                       (length different)
                       (length refused)))
        (kill-emacs (if diffs 1 0))))))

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

(ert-deftest tl-corpus-normalizes-fresh-generator-names ()
  "Two lowerings that differ only in fresh-name numbering compare equal.
The renaming is one-to-one, so a name reused in the same form still
matches, while a different name stays a difference."
  (should (equal (tl-corpus-normalize-fresh
                  '(Let ((%gl1 1) (%gl2 2)) (Seq %gl1 %gl2)))
                 (tl-corpus-normalize-fresh
                  '(Let ((%gl3 1) (%gl4 2)) (Seq %gl3 %gl4)))))
  (should-not (equal (tl-corpus-normalize-fresh
                      '(Let ((%gl1 1) (%gl2 2)) (Seq %gl1 %gl1)))
                     (tl-corpus-normalize-fresh
                      '(Let ((%gl3 1) (%gl4 2)) (Seq %gl3 %gl4))))))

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

(ert-deftest tl-corpus-known-reference-differences-name-their-cause ()
  "Every recorded reference-only failure explains itself by file.
An unknown failure prints without a reason, so it is never mistaken
for one of these."
  (should (equal (mapcar #'car tl-corpus--known-reference-lowering-differences)
                 '("aldor_gloopd.as"
                   "base/sal_iterable.as"
                   "base/sal_syntax.as"
                   "lisp/sal_sexpr.as"
                   "util/sal_fname.as")))
  (dolist (pair tl-corpus--known-reference-lowering-differences)
    (should (stringp (cdr pair)))
    (should (> (length (cdr pair)) 20))
    (should (eq (tl-corpus--known-reference-difference (car pair))
                (cdr pair))))
  (should-not (tl-corpus--known-reference-difference "unknown.as")))

(ert-deftest tl-corpus-parse-differential ()
  "Every corpus file parses to the tree `aldor -Fap' writes."
  (skip-unless (tl-corpus-available-p))
  (let ((diffs (tl-corpus-parse-report)))
    (when diffs
      (tl-corpus--print-parse-difference (car diffs)))
    (should-not diffs)))

(provide 'corpus)
;;; corpus.el ends here
