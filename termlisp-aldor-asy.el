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
`|String|' becomes `String'.  The archive spells the operator `#' as
`|#|', which `tl-aldor-asy--read-file' rewrites to a private
placeholder before reading; a real operation named `hash' is also
written `|hash|', so the two must not share a spelling."
  (let ((text (symbol-name symbol)))
    (cond
     ((equal text "|termlisp-asy-sharp|") (intern "#"))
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
      (replace-match "|termlisp-asy-sharp|" t t))
    (goto-char (point-min))
    (tl-aldor-asy--fix-tree (read (current-buffer)))))

(defun tl-aldor-asy--type (node &optional self)
  "Convert archive type NODE to the annotated shape the lowering reads.
Every bare name becomes an `Id'; a `Declare' keeps only its name and
type, dropping the archive's property alist.  SELF, the domain whose
summary declares the type, resolves `%' to that domain, since an
export's `%' means the exporting domain and not an anonymous type."
  (cond
   ((symbolp node)
    (if (and self (eq (tl-aldor-asy--canonical-name node) '%))
        (tl-abn-id self)
      (tl-abn-id (tl-aldor-asy--canonical-name node))))
   ((not (consp node)) node)
   ((eq (car node) 'Declare)
    (list 'Declare
          (tl-aldor-asy--type (nth 1 node) self)
          (tl-aldor-asy--type (nth 2 node) self)))
   (t
    (cons (car node) (mapcar (lambda (x) (tl-aldor-asy--type x self))
                             (cdr node))))))

(defun tl-aldor-asy--exports (declare)
  "Return (NAME . ENTRIES) for one top-level archive DECLARE.
ENTRIES is a list of (EXPORT-NAME SRCPOS . TYPE) in archive order."
  (let ((name (tl-aldor-asy--canonical-name (nth 1 declare)))
        (entries nil))
    (dolist (key '(domExports catExports))
      (dolist (entry (cdr (assq key (nth 3 declare))))
        (when (and (consp entry) (eq (car entry) 'Declare))
          (let ((export (tl-aldor-asy--canonical-name (nth 1 entry)))
                (type (tl-aldor-asy--type (nth 2 entry) name)))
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

(defun tl-aldor-asy--domain-params (declare)
  "Return the type parameter names of archive DECLARE, or nil.
The archive records a parameterised domain's arguments in the `Define'
that follows its name, as `(Apply -> (Declare t Type) ...)'."
  (let* ((define (nth 2 declare))
         (type (cond
                ((and (consp define) (eq (car define) 'Define))
                 (nth 1 define))
                ((and (consp define) (eq (car define) 'Apply))
                 define)
                (t nil))))
    (when (and (tl-abn-node-p type 'Apply)
               (let ((head (nth 1 type)))
                 (eq (if (symbolp head) head (tl-abn-id-name head)) '->)))
      (let ((params (nth 2 type)))
        (delq nil
              (mapcar (lambda (param)
                        (when (tl-abn-node-p param 'Declare)
                          (let ((name (nth 1 param)))
                            (tl-aldor-asy--canonical-name
                             (if (symbolp name) name (tl-abn-id-name name))))))
                      (cond
                       ((tl-abn-node-p params 'Comma) (cdr params))
                       ((tl-abn-node-p params 'Declare) (list params))
                       (t nil))))))))

(defvar tl-aldor-asy--params-index nil
  "Cached domain-to-type-parameter table built with the export index.")

(defun tl-aldor-asy--build-index ()
  "Return a hash table mapping canonical domain names to export entries.
The domain type parameters found in the same pass are cached in
`tl-aldor-asy--params-index'."
  (let ((index (make-hash-table :test #'eq)))
    (setq tl-aldor-asy--params-index (make-hash-table :test #'eq))
    (dolist (file (tl-aldor-asy--files))
      (condition-case nil
          (let ((tree (tl-aldor-asy--read-file file)))
            (dolist (declare tree)
              (when (and (consp declare) (eq (car declare) 'Declare))
                (let* ((pair (tl-aldor-asy--exports declare))
                       (name (car pair))
                       (entries (cdr pair)))
                  (when name
                    (let ((params (tl-aldor-asy--domain-params declare)))
                      (when params
                        (puthash name params tl-aldor-asy--params-index))))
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
  "Return ENTRIES with exact duplicates removed.
Entries for the same name but different types are overloads and are
kept in archive order; the scope pass scores every candidate."
  (let ((seen (make-hash-table :test #'equal))
        (out nil))
    (dolist (entry entries)
      (unless (gethash entry seen)
        (puthash entry t seen)
        (push entry out)))
    (nreverse out)))

(defun tl-aldor-asy-domain-params (domain)
  "Return the type parameter names of DOMAIN from its archive summary.
The names are canonicalised the way `-Fabn' writes them.  A domain
without a summary or without parameters yields nil."
  (tl-aldor-asy-index)
  (and tl-aldor-asy--params-index
       (gethash (tl-aldor-asy--canonical-name domain)
                tl-aldor-asy--params-index)))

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

(defun tl-aldor-asy-exports-with-domain (domain)
  "Return DOMAIN's exported entries paired with their exporting domain.
Each result is (EXPORTING-DOMAIN . ENTRY).  The pseudo-domain
`AldorLib' unions every summary in the index while preserving each
entry's real exporting domain, which the reference ABN records as
the syme's exporter and the lowering needs to name the right method."
  (let* ((name (tl-aldor-asy--canonical-name domain))
         (index (tl-aldor-asy-index))
         (seen (make-hash-table :test #'equal))
         (out nil))
    (cl-labels ((add (owner entries)
                  (dolist (entry entries)
                    (let ((pair (cons owner entry)))
                      (unless (gethash pair seen)
                        (puthash pair t seen)
                        (push pair out))))))
      (if (eq name 'AldorLib)
          (maphash (lambda (owner entries) (add owner entries)) index)
        (add name (gethash name index))))
    (nreverse out)))

(provide 'termlisp-aldor-asy)
;;; termlisp-aldor-asy.el ends here
