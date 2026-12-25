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

(defvar tl-aldor-asy--original-types nil
  "Map an export entry to its declaration type before `%' resolution.
An archive summary writes `%' for the exporting domain.  The exported
entry's type resolves `%' to that domain for use at a call site, while
the reference ABN's `original' syme keeps the generic declaration type
with `%' intact.  This table pairs each entry with that raw type.")

(defvar tl-aldor-asy--declarations nil
  "Cached association of every top-level archive declaration.
Each value is a plist with `:name', `:lib', `:params' and `:kind'.
Unlike the export index this includes types and categories with no
exports of their own, so the scope pass can bind prelude/domain names.")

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
              (let* ((raw (tl-aldor-asy--type (nth 2 entry) nil))
                     (entry (cons export (cons nil type))))
                (when (and tl-aldor-asy--original-types entry)
                  (puthash entry raw tl-aldor-asy--original-types))
                (push entry entries)))))))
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

(defvar tl-aldor-asy--fricas-p nil
  "Non-nil while resolving a file that includes the FriCAS header.
The FriCAS library has no textual `.asy' summaries, so the scope pass
selects the reference compiler's FriCAS library names and supplies the
operations of `Integer' from the installed Aldor summary instead.")

(defconst tl-aldor-asy--fricas-libraries
  '((Boolean . "BOOLEAN.ao")
    (Integer . "axextend.ao")
    (SingleInteger . "axextend.ao")
    (List . "axextend.ao")
    (MachineInteger . "MINT.ao")
    (Float . "axlit.ao")
    (DoubleFloat . "axlit.ao")
    (String . "axlit.ao")
    (Complex . "COMPCAT.ao")
    (Character . "CHAR.ao")
    (Record . "lang.ao")
    (Union . "lang.ao")
    (Cross . "lang.ao")
    (Type . "lang.ao")
    (Literal . "lang.ao")
    (Category . "lang.ao")
    (Enumeration . "lang.ao")
    (Generator . "lang.ao")
    (-> . "lang.ao")
    (->* . "lang.ao")
    (Machine . "minimach.ao")
    (PrimitiveArray . "PRIMARR.ao")
    (OutputForm . "OUTFORM.ao")
    (Fraction . "AMR.ao")
    (Set . "SET.ao")
    (Table . "TABLE.ao"))
  "Archive library names the FriCAS prelude uses for shared type names.
The reference compiler exposes these names as `exporter (lib . ...)'
cells; they are not read from an installed Aldor `.asy' summary.")

(defconst tl-aldor-asy--fricas-integer-libraries
  '((+ . "ABELSG.ao")
    (- . "ABELGRP.ao")
    (* . "MAGMA.ao")
    (< . "PORDER.ao")
    (<= . "PORDER.ao")
    (> . "PORDER.ao")
    (>= . "PORDER.ao")
    (= . "BASTYPE.ao")
    (~= . "BASTYPE.ao")
    (abs . "OAGROUP.ao")
    (gcd . "GCDDOM.ao")
    (zero? . "ABELMON.ao")
    (one? . "MAGMAWU.ao")
    (min . "ORDSET.ao")
    (max . "ORDSET.ao")
    (\1 . "MAGMAWU.ao"))
  "FriCAS library names of operations exported by `Integer'.")

(defun tl-aldor-asy--fricas-library (name)
  "Return the FriCAS library overriding NAME, or nil."
  (and tl-aldor-asy--fricas-p
       (cdr (assq name tl-aldor-asy--fricas-libraries))))

(defun tl-aldor-asy--rename-type (type from to)
  "Return a copy of TYPE with every Id named FROM renamed to TO."
  (cond
   ((tl-abn-node-p type 'Id)
    (if (eq (tl-abn-id-name type) from)
        (tl-abn-id to)
      (let ((copy (tl-abn-id (tl-abn-id-name type)
                             (tl-abn-id-srcpos type))))
        copy)))
   ((consp type)
    (cons (car type)
          (mapcar (lambda (part)
                    (if (consp part)
                        (tl-aldor-asy--rename-type part from to)
                      part))
                  (cdr type))))
   (t type)))

(defun tl-aldor-asy--register-original (entry raw)
  "Record RAW as ENTRY's declaration type when ENTRY is a cons.
Return ENTRY."
  (when (and tl-aldor-asy--original-types (consp entry))
    (puthash entry raw tl-aldor-asy--original-types))
  entry)

(defun tl-aldor-asy--fricas-integer-entries (entries)
  "Return ENTRIES of `AldorInteger' retyped as exports of `Integer'."
  (mapcar (lambda (entry)
            (let* ((raw (gethash entry tl-aldor-asy--original-types))
                   (copy (cons (car entry)
                               (cons (cadr entry)
                                     (tl-aldor-asy--rename-type
                                      (cddr entry) 'AldorInteger 'Integer)))))
              (tl-aldor-asy--register-original
               copy
               (and raw (tl-aldor-asy--rename-type
                         raw 'AldorInteger 'Integer)))))
          entries))

(defun tl-aldor-asy-original-type (entry)
  "Return ENTRY's declaration type with `%' preserved, or nil.
ENTRY is an alias-free export entry from a summary.  When the entry
has no recorded raw type, its exported type is returned instead."
  (or (and tl-aldor-asy--original-types
           (gethash entry tl-aldor-asy--original-types))
      (cddr entry)))

(defun tl-aldor-asy--fricas-owner-entries (owner entries)
  "Return OWNER's ENTRIES as visible through the FriCAS library.
Outside a FriCAS program every summary keeps its own exporting name,
so the Aldor library still exposes `AldorInteger' rather than `Integer'."
  (if (and tl-aldor-asy--fricas-p (eq owner 'AldorInteger))
      (cons 'Integer (tl-aldor-asy--fricas-integer-entries entries))
    (cons owner entries)))

(defun tl-aldor-asy-library-for (domain &optional export)
  "Return the archive library declaring DOMAIN, or EXPORT of DOMAIN.
The library follows the reference compiler's choice: Aldor summaries
keep their `.asy' library, while a FriCAS program uses the FriCAS
library table and the per-operation table for `Integer'."
  (let* ((decls (tl-aldor-asy-declarations))
         (info (cl-find domain decls
                        :key (lambda (decl) (plist-get decl :name))))
         (base (and info (plist-get info :lib))))
    (if (not tl-aldor-asy--fricas-p)
        base
      (or (and (eq domain 'Integer)
               export
               (cdr (assq export
                          tl-aldor-asy--fricas-integer-libraries)))
          (tl-aldor-asy--fricas-library domain)
          base))))

(defun tl-aldor-asy--build-index ()
  "Return a hash table mapping canonical domain names to export entries.
The domain type parameters and every top-level declaration found in
the same pass are cached in `tl-aldor-asy--params-index' and
`tl-aldor-asy--declarations'."
  (let ((index (make-hash-table :test #'eq))
        (decls (make-hash-table :test #'eq)))
    (setq tl-aldor-asy--params-index (make-hash-table :test #'eq))
    (setq tl-aldor-asy--original-types (make-hash-table :test #'eq))
    (dolist (file (tl-aldor-asy--files))
      (condition-case nil
          (let ((tree (tl-aldor-asy--read-file file)))
            (dolist (declare tree)
              (when (and (consp declare) (eq (car declare) 'Declare))
                (let* ((pair (tl-aldor-asy--exports declare))
                       (name (car pair))
                       (entries (cdr pair))
                       (info (tl-aldor-asy--declaration-info declare file)))
                  (when info
                    (let ((decl-name (plist-get info :name)))
                      ;; A name declared in several summaries keeps the
                      ;; richest signature; later summaries supply a
                      ;; fallback when the earlier one had none.  The
                      ;; explicit library preference below keeps the
                      ;; reference compiler's choice for shared names.
                      (unless (gethash decl-name decls)
                        (puthash decl-name info decls))))
                  (when name
                    (let ((params (tl-aldor-asy--domain-params declare)))
                      (when params
                        (puthash name params tl-aldor-asy--params-index))))
                  (when (and name entries)
                    (puthash name
                             (append entries (gethash name index))
                             index))))))
        (error nil)))
    (setq tl-aldor-asy--declarations
          (let (out)
            (maphash
             (lambda (name info)
               (let* ((override
                       (cdr (assq name
                                  '((MachineInteger . "sal_random.ao")
                                    (AldorInteger . "sal_int.ao")
                                    (Integer . "sal_int.ao")
                                    (Record . "sal_lang.ao")
                                    (Union . "sal_base.ao")
                                    (Tuple . "sal_lang.ao")
                                    (Cross . "sal_lang.ao")
                                    (Type . "sal_lang.ao")
                                    (Category . "sal_lang.ao")
                                    (-> . "sal_lang.ao")
                                    (->* . "sal_lang.ao")
                                    (Literal . "sal_lang.ao")
                                    (Enumeration . "sal_lang.ao")
                                    (Join . "sal_lang.ao")
                                    (Machine . "sal_lang.ao")
                                    (Boolean . "sal_bool.ao")
                                    (String . "sal_string.ao")
                                    (Character . "sal_base.ao")
                                    (Pointer . "sal_base.ao")
                                    (List . "sal_list.ao")
                                    (Generator . "sal_gen.ao")))))
                      (entry (if override
                                 (plist-put (copy-sequence info)
                                            :lib override)
                               info)))
                 (push entry out)))
             decls)
            (sort out (lambda (a b)
                        (string< (symbol-name (plist-get a :name))
                                 (symbol-name (plist-get b :name)))))))
    index))

(defvar tl-aldor-asy--index nil
  "Cached domain-to-exports table built by `tl-aldor-asy-index'.")

(defun tl-aldor-asy--library-name (file)
  "Return the archive library name for summary FILE."
  (concat (file-name-sans-extension (file-name-nondirectory file)) ".ao"))

(defun tl-aldor-asy--declaration-info (declare file)
  "Return declaration metadata for archive DECLARE in FILE, or nil."
  (when (and (consp declare)
             (eq (car declare) 'Declare)
             (symbolp (nth 1 declare)))
    (let* ((name (tl-aldor-asy--canonical-name (nth 1 declare)))
           (attrs (nth 3 declare))
           (kind (if (assq 'catExports attrs) 'category 'domain)))
      (list :name name
            :lib (tl-aldor-asy--library-name file)
            :params (tl-aldor-asy--domain-params declare)
            :kind kind))))

(defun tl-aldor-asy-declarations ()
  "Return metadata for every top-level declaration in the archive.
Each entry is a plist with `:name', `:lib', `:params' and `:kind'.
In a FriCAS program the `:lib' name follows the FriCAS library table.
The result is cached alongside the export index and reset whenever the
export index is rebuilt."
  (tl-aldor-asy-index)
  (if tl-aldor-asy--fricas-p
      (mapcar (lambda (decl)
                (let* ((name (plist-get decl :name))
                       (lib (tl-aldor-asy--fricas-library name)))
                  (if (and lib (not (equal lib (plist-get decl :lib))))
                      (plist-put (copy-sequence decl) :lib lib)
                    decl)))
              tl-aldor-asy--declarations)
    tl-aldor-asy--declarations))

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
stands for the union of every summary in the index, and in a FriCAS
program `FriCASLib' is that union with `Integer' supplied from
`AldorInteger'."
  (let* ((name (tl-aldor-asy--canonical-name domain))
         (index (tl-aldor-asy-index)))
    (cond
     ((or (eq name 'AldorLib)
          (and tl-aldor-asy--fricas-p (eq name 'FriCASLib)))
      (let (all)
        (maphash (lambda (domain entries)
                   (setq all
                         (append
                          (cdr (tl-aldor-asy--fricas-owner-entries
                                domain entries))
                          all)))
                 index)
        (tl-aldor-asy--unique all)))
     ((and tl-aldor-asy--fricas-p (eq name 'Integer))
      (tl-aldor-asy--fricas-integer-entries (gethash 'AldorInteger index)))
     (t
      (tl-aldor-asy--unique (gethash name index))))))

(defun tl-aldor-asy-exports-with-domain (domain)
  "Return DOMAIN's exported entries paired with their exporting domain.
Each result is (EXPORTING-DOMAIN . ENTRY).  The pseudo-domain
`AldorLib' unions every summary in the index while preserving each
entry's real exporting domain, which the reference ABN records as
the syme's exporter and the lowering needs to name the right method.
A FriCAS program treats `FriCASLib' the same way."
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
      (cond
       ((or (eq name 'AldorLib)
            (and tl-aldor-asy--fricas-p (eq name 'FriCASLib)))
        (maphash (lambda (owner entries)
                   (let ((pair (tl-aldor-asy--fricas-owner-entries
                                owner entries)))
                     (add (car pair) (cdr pair))))
                 index))
       ((and tl-aldor-asy--fricas-p (eq name 'Integer))
        (add 'Integer
             (tl-aldor-asy--fricas-integer-entries
              (gethash 'AldorInteger index))))
       (t (add name (gethash name index)))))
    (nreverse out)))

(provide 'termlisp-aldor-asy)
;;; termlisp-aldor-asy.el ends here
