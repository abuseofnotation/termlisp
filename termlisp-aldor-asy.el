;;; termlisp-aldor-asy.el --- read Aldor archive export summaries -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; `import from D' names every export of D without writing the list in
;; the importing source.  The reference compiler gets those names from
;; the compiled `.ao' archive; the installed library also supplies a
;; textual `.asy' summary next to it.  This file reads the summary and
;; turns a domain's `domExports' and `catExports' into the same
;; (NAME SRCPOS . TYPE) entries the written-declaration scope pass uses.
;;
;; The summary is an s-expression whose symbols are bar-quoted the way
;; Aldor writes identifiers (`|String|') and whose `|#|' operator the
;; Emacs reader would otherwise take as a block comment.  Those symbols
;; are normalised before the tree is used.  Types keep their structure
;; but gain the `Id' wrappers the scope and lowering accessors expect,
;; so a recovered export type behaves like one spliced from a source
;; `Declare'.
;;
;; Only exports are read: method bodies, instance tables and positions
;; in the archive are ignored.  A missing `.asy' simply yields no
;; binding, and the caller reports the unresolved name as before.

;;; Code:

(require 'cl-lib)
(require 'termlisp-abn)

(defcustom tl-aldor-asy-roots
  (let ((local (expand-file-name "~/.local/share/aldor/lib/aldor")))
    (append (and (file-directory-p local) (list local))
            (list "/usr/local/lib/aldor/lib/aldor"
                  "/usr/lib/aldor/lib/aldor")))
  "Directories searched for installed Aldor `.asy' summaries.
The first directory that contains a domain's summary supplies its
exports.  Set this to nil to disable archive export lookup."
  :type '(repeat directory)
  :group 'termlisp)

(defun tl-aldor-asy--canonical-name (name)
  "Return NAME as the `-Fabn' reader writes it.
This duplicates the scope pass's rule so the loader can be used
without loading the scope file: an all-uppercase identifier is
downcased, while a name that already has a lowercase letter is kept."
  (let ((text (and name (symbol-name name))))
    (if (and text (let ((case-fold-search nil))
                    (not (string-match-p "[a-z]" text))))
        (intern (downcase text))
      name)))

(defun tl-aldor-asy--fix-symbol (symbol)
  "Return SYMBOL with its archive quoting removed.
`|String|' becomes `String'; the escaped `|hash|' placeholder becomes
the operator `#'."
  (let ((text (symbol-name symbol)))
    (cond
     ((equal text "|hash|") (intern "#"))
     ((and (> (length text) 1)
           (eq (aref text 0) ?|)
           (eq (aref text (1- (length text))) ?|))
      (intern (substring text 1 -1)))
     (t symbol))))

(defun tl-aldor-asy--fix-tree (tree)
  "Return TREE with every archive-quoted symbol normalised."
  (cond
   ((symbolp tree) (tl-aldor-asy--fix-symbol tree))
   ((consp tree)
    (cons (tl-aldor-asy--fix-tree (car tree))
          (tl-aldor-asy--fix-tree (cdr tree))))
   (t tree)))

(defun tl-aldor-asy--read-file (file)
  "Return the s-expression in the `.asy' FILE.
`|#|' is replaced before reading so the Emacs reader does not treat
its tail as the start of a block comment."
  (with-temp-buffer
    (insert-file-contents file)
    (goto-char (point-min))
    (while (search-forward "|#|" nil t)
      (replace-match "|hash|" t t))
    (goto-char (point-min))
    (tl-aldor-asy--fix-tree (read (current-buffer)))))

(defun tl-aldor-asy--type (node)
  "Convert archive type NODE to the annotated shape the lowering reads.
Every bare name becomes an `Id'; a `Declare' keeps only its name and
type, dropping the archive's property alist."
  (cond
   ((symbolp node)
    (tl-abn-id (tl-aldor-asy--canonical-name node)))
   ((not (consp node)) node)
   ((eq (car node) 'Declare)
    (list 'Declare
          (tl-aldor-asy--type (nth 1 node))
          (tl-aldor-asy--type (nth 2 node))))
   (t
    (cons (car node) (mapcar #'tl-aldor-asy--type (cdr node))))))

(defun tl-aldor-asy--exports (declare)
  "Return (NAME . ENTRIES) for one top-level archive DECLARE.
ENTRIES is a list of (EXPORT-NAME SRCPOS . TYPE) in archive order."
  (let ((name (tl-aldor-asy--canonical-name (nth 1 declare)))
        (entries nil))
    (dolist (key '(domExports catExports))
      (dolist (entry (cdr (assq key (nth 3 declare))))
        (when (and (consp entry) (eq (car entry) 'Declare))
          (let ((export (tl-aldor-asy--canonical-name (nth 1 entry)))
                (type (tl-aldor-asy--type (nth 2 entry))))
            (when (and export type)
              (push (cons export (cons nil type)) entries))))))
    (cons name (nreverse entries))))

(defun tl-aldor-asy--files ()
  "Return every `.asy' file under `tl-aldor-asy-roots', in root order."
  (let (files)
    (dolist (root tl-aldor-asy-roots)
      (when (file-directory-p root)
        (setq files
              (append files
                      (sort (directory-files-recursively root "\\.asy\\'")
                            #'string<)))))
    files))

(defun tl-aldor-asy--build-index ()
  "Return a hash table mapping canonical domain names to export entries."
  (let ((index (make-hash-table :test #'eq)))
    (dolist (file (tl-aldor-asy--files))
      (condition-case nil
          (let ((tree (tl-aldor-asy--read-file file)))
            (dolist (declare tree)
              (when (and (consp declare) (eq (car declare) 'Declare))
                (let* ((pair (tl-aldor-asy--exports declare))
                       (name (car pair))
                       (entries (cdr pair)))
                  (when (and name entries)
                    (puthash name
                             (append entries (gethash name index))
                             index))))))
        (error nil)))
    index))

(defvar tl-aldor-asy--index nil
  "Cached domain-to-exports table built by `tl-aldor-asy-index'.")

(defun tl-aldor-asy-index ()
  "Return the cached archive export index, building it on first use."
  (or tl-aldor-asy--index
      (setq tl-aldor-asy--index (tl-aldor-asy--build-index))))

(defun tl-aldor-asy--arrow-entry-p (entry)
  "Return non-nil when ENTRY's type is an arrow application."
  (let ((type (cddr entry)))
    (and (tl-abn-node-p type 'Apply)
         (equal (tl-abn-id-name (nth 1 type)) '->))))

(defun tl-aldor-asy--unique (entries)
  "Return ENTRIES with one entry per name, preferring an arrow type."
  (let ((table (make-hash-table :test #'eq))
        (order nil))
    (dolist (entry entries)
      (let* ((name (car entry))
             (old (gethash name table)))
        (unless old (push name order))
        (when (or (null old)
                  (and (tl-aldor-asy--arrow-entry-p entry)
                       (not (tl-aldor-asy--arrow-entry-p old))))
          (puthash name entry table))))
    (mapcar (lambda (name) (gethash name table)) (nreverse order))))

(defun tl-aldor-asy-exports (domain)
  "Return the exported entries of DOMAIN, or nil when no summary has it.
Each entry is (NAME SRCPOS . TYPE) with TYPE in the annotated shape
`tl-aldor-scope--annotate' expects.  DOMAIN is a symbol; `AldorLib'
stands for the union of every summary in the index."
  (let* ((name (tl-aldor-asy--canonical-name domain))
         (index (tl-aldor-asy-index)))
    (cond
     ((eq name 'AldorLib)
      (let (all)
        (maphash (lambda (_domain entries)
                   (setq all (append entries all)))
                 index)
        (tl-aldor-asy--unique all)))
     (t
      (tl-aldor-asy--unique (gethash name index))))))

(provide 'termlisp-aldor-asy)
;;; termlisp-aldor-asy.el ends here
