;;; termlisp-aldor-linear.el --- Pile layout for Aldor -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; Aldor source in `#pile' sections is delimited by indentation rather
;; than by semicolons.  This module reproduces the reference
;; lineariser's translation of newlines and indentation into bracket
;; tokens, following `linear.c':
;;
;;   #settab   opens a block of more deeply indented lines
;;   #backset  separates two sibling lines of a block
;;   #backtab  closes the block
;;
;; The pass works on tokens rather than text because the lexer has
;; already found the token boundaries: it groups tokens into lines by
;; their source positions, builds a tree of lines and piles, applies the
;; two-dimensional piling rules, and emits the markers in place of the
;; `#pile' and `#endpile' tokens.
;;
;; The rules are the reference ones: two lines at the same indentation
;; are siblings, a more indented line nests inside the previous one, and
;; line breaks are ignored inside `{ ... }'.  A line ending in `then',
;; `else', `with', `add', `try', `but', `catch', `finally' or `always'
;; takes the following lines as its block even when they are not
;; indented.

;;; Code:

(require 'cl-lib)
(require 'termlisp-base)
(require 'termlisp-aldor-lexer)

;;; Line tree

(cl-defstruct (tl-aldor-lnt (:constructor tl-aldor-lnt--make)
                            (:copier nil))
  "A node of the line tree built from a token stream."
  (kind 'toks :documentation "One of `tok', `toks', `nodes' or `pile'.")
  (indent -1 :documentation "Column of the line's first meaningful token.")
  (tokens nil :documentation "The tokens of a `tok' or `toks' node.")
  (children nil :documentation "The child nodes of a `nodes' or `pile' node."))

(defconst tl-aldor-linear--followers
  '("and" "always" "but" "catch" "else" "finally" "from" "in" "of" "or"
    "pretend" "then" "to" "where" "," "$" ":=" ":" ":*" "::" "." "=="
    "==>" "+->" "+->*")
  "Tokens that cannot begin a new statement.")

(defconst tl-aldor-linear--closers '("]" "}" ")" "|]" "|}" "|)")
  "Closing tokens that cannot begin a new statement.")

(defconst tl-aldor-linear--openers '("(" "[" "{" "(|" "[|" "{|")
  "Opening tokens after which a line break does not end a statement.")

(defconst tl-aldor-linear--pile-prefixes
  '("then" "else" "with" "add" "try" "but" "catch" "finally" "always")
  "Words that take the following lines as a block.")

(defconst tl-aldor-linear--marker-texts '("#settab" "#backset" "#backtab")
  "Spellings of the layout markers this pass emits.")

;;; Token helpers

(defun tl-aldor-linear--token-column (token)
  "Return the 0-based column of TOKEN."
  (nth 2 (tl-aldor-token-start token)))

(defun tl-aldor-linear--at-op-p (token text)
  "Return non-nil when TOKEN is the operator TEXT."
  (and (eq (tl-aldor-token-kind token) 'op)
       (equal (tl-aldor-token-text token) text)))

(defun tl-aldor-linear--pile-start-p (token)
  "Return non-nil when TOKEN is a `#pile' marker."
  (and (eq (tl-aldor-token-kind token) 'sys)
       (equal (tl-aldor-token-text token) "#pile")))

(defun tl-aldor-linear--pile-end-p (token)
  "Return non-nil when TOKEN is a `#endpile' marker."
  (and (eq (tl-aldor-token-kind token) 'sys)
       (equal (tl-aldor-token-text token) "#endpile")))

(defun tl-aldor-linear--brace-open-p (token)
  "Return non-nil when TOKEN opens a brace block."
  (tl-aldor-linear--at-op-p token "{"))

(defun tl-aldor-linear--brace-close-p (token)
  "Return non-nil when TOKEN closes a brace block."
  (tl-aldor-linear--at-op-p token "}"))

(defun tl-aldor-linear--marker-p (node text)
  "Return non-nil when NODE is a single marker token spelled TEXT."
  (and node
       (eq (tl-aldor-lnt-kind node) 'tok)
       (eq (tl-aldor-token-kind (car (tl-aldor-lnt-tokens node))) 'sys)
       (equal (tl-aldor-token-text (car (tl-aldor-lnt-tokens node))) text)))

(defun tl-aldor-linear--keyword-token (org text)
  "Return a marker token spelled TEXT, positioned like ORG.
ORG may be nil, in which case the position is unknown."
  (tl-aldor-token--make
   :kind 'sys :text text
   :start (if org (tl-aldor-token-start org) (list nil 1 0))
   :end (if org (tl-aldor-token-end org) (list nil 1 0))))

;;; Tree construction

(defun tl-aldor-linear--indentation (tokens index)
  "Return the indentation of the line at TOKENS INDEX.
A leading `@' label is skipped, as in `linIndentation'.  Return -1
when the line has no meaningful token."
  (let* ((length (length tokens))
         (token (and (< index length) (aref tokens index)))
         (at (and token (tl-aldor-linear--at-op-p token "@"))))
    (cond
     ((null token) -1)
     (at
      ;; The reference skips `@' and its id, so a label alone on a line
      ;; is blank for layout purposes.
      (let ((next (and (< (+ index 2) length) (aref tokens (+ index 2)))))
        (if (and next (not (tl-aldor-token-line-start next)))
            (tl-aldor-linear--token-column next)
          -1)))
     (t (tl-aldor-linear--token-column token)))))

(defun tl-aldor-linear--tok-node (token)
  "Return a leaf node for TOKEN."
  (tl-aldor-lnt--make :kind 'tok :indent (tl-aldor-linear--token-column token)
                      :tokens (list token)))

(defun tl-aldor-linear--make-line (children indent ntoks)
  "Return a line node of CHILDREN at INDENT with NTOKS plain tokens."
  (cond
   ((null children) (tl-aldor-lnt--make :kind 'toks :indent indent))
   ((= (length children) 1) (car children))
   ((= ntoks (length children))
    (tl-aldor-lnt--make
     :kind 'toks :indent indent
     :tokens (mapcar (lambda (node) (car (tl-aldor-lnt-tokens node)))
                     children)))
   (t (tl-aldor-lnt--make :kind 'nodes :indent indent
                          :children children))))

(defun tl-aldor-linear--make-nodes (children indent)
  "Return a concatenation node of CHILDREN at INDENT."
  (tl-aldor-lnt--make :kind 'nodes :indent indent :children children))

(defun tl-aldor-linear--make-pile (children indent)
  "Return a pile node of CHILDREN at INDENT."
  (tl-aldor-lnt--make :kind 'pile :indent indent :children children))

(defun tl-aldor-linear--do-line (tokens index)
  "Build one line node from TOKENS at INDEX.
Return (NODE . NEXT-INDEX).  Newlines are implicit in the token
positions, so the line ends when the source line changes."
  (let* ((length (length tokens))
         (indent (tl-aldor-linear--indentation tokens index))
         (children nil)
         (ntoks 0)
         (first t)
         (done nil))
    (while (not done)
      (let ((token (and (< index length) (aref tokens index))))
        (cond
         ((null token) (setq done t))
         ((and (not first) (tl-aldor-token-line-start token))
          (setq done t))
         ((tl-aldor-linear--pile-start-p token)
          (let ((result (tl-aldor-linear--do-pile tokens index)))
            (push (car result) children)
            (setq index (cdr result))))
         ((tl-aldor-linear--pile-end-p token) (setq done t))
         ((tl-aldor-linear--brace-open-p token)
          (let ((result (tl-aldor-linear--do-dont-pile tokens index)))
            (push (car result) children)
            (setq index (cdr result))))
         ((tl-aldor-linear--brace-close-p token)
          (push (tl-aldor-linear--tok-node token) children)
          (setq index (1+ index))
          (setq done t))
         (t
          (push (tl-aldor-linear--tok-node token) children)
          (setq ntoks (1+ ntoks))
          (setq index (1+ index))))
        (setq first nil)))
    (cons (tl-aldor-linear--make-line (nreverse children) indent ntoks)
          index)))

(defun tl-aldor-linear--do-dont-pile (tokens index)
  "Build a brace block node from TOKENS at INDEX.
The block starts with `{' and runs to the matching `}'.
Return (NODE . NEXT-INDEX)."
  (let* ((length (length tokens))
         (first (aref tokens index))
         (indent (tl-aldor-linear--indentation tokens index))
         (children (list (tl-aldor-linear--tok-node first)))
         (index (1+ index))
         (depth 0)
         (done nil))
    (while (not done)
      (let ((token (and (< index length) (aref tokens index))))
        (cond
         ((null token) (setq done t))
         ((tl-aldor-linear--pile-start-p token)
          (let ((result (tl-aldor-linear--do-pile tokens index)))
            (push (car result) children)
            (setq index (cdr result))))
         (t
          (when (tl-aldor-linear--brace-open-p token)
            (setq depth (1+ depth)))
          (when (tl-aldor-linear--brace-close-p token)
            (setq depth (1- depth)))
          (push (tl-aldor-linear--tok-node token) children)
          (setq index (1+ index))
          (when (< depth 0) (setq done t))))))
    (cons (tl-aldor-linear--make-nodes (nreverse children) indent) index)))

(defun tl-aldor-linear--do-pile (tokens index)
  "Build a pile node from TOKENS at INDEX, which holds `#pile'.
Return (NODE . NEXT-INDEX)."
  (let* ((length (length tokens))
         (first (aref tokens index))
         (indent (tl-aldor-linear--indentation tokens index))
         (children (list (tl-aldor-linear--tok-node first)))
         (index (1+ index))
         (done nil))
    (while (not done)
      (let ((token (and (< index length) (aref tokens index))))
        (cond
         ((null token)
          ;; A pile that runs to end of file is closed implicitly, as in
          ;; the reference lineariser.
          (let ((last (tl-aldor-linear--last-token (car children))))
            (push (tl-aldor-linear--tok-node
                   (tl-aldor-linear--keyword-token last "#endpile"))
                  children))
          (setq done t))
         ((tl-aldor-linear--pile-end-p token)
          (push (tl-aldor-linear--tok-node token) children)
          (setq index (1+ index))
          (setq done t))
         (t
          (let ((result (tl-aldor-linear--do-line tokens index)))
            (push (car result) children)
            (setq index (cdr result)))))))
    (cons (tl-aldor-linear--make-pile (nreverse children) indent) index)))

(defun tl-aldor-linear--from-tokens (tokens)
  "Build the top-level line tree of TOKENS."
  (let* ((length (length tokens))
         (indent (tl-aldor-linear--indentation tokens 0))
         (children nil)
         (ntoks 0)
         (index 0))
    (while (< index length)
      (let ((token (aref tokens index)))
        (if (tl-aldor-linear--pile-start-p token)
            (let ((result (tl-aldor-linear--do-pile tokens index)))
              (push (car result) children)
              (setq index (cdr result)))
          (push (tl-aldor-linear--tok-node token) children)
          (setq ntoks (1+ ntoks))
          (setq index (1+ index)))))
    (tl-aldor-linear--make-line (nreverse children) indent ntoks)))

;;; Tree utilities

(defun tl-aldor-linear--first-token (node)
  "Return the first token of NODE, or nil."
  (cond
   ((null node) nil)
   ((memq (tl-aldor-lnt-kind node) '(tok toks))
    (car (tl-aldor-lnt-tokens node)))
   (t (cl-loop for child in (tl-aldor-lnt-children node)
               thereis (tl-aldor-linear--first-token child)))))

(defun tl-aldor-linear--last-token (node)
  "Return the last token of NODE, or nil."
  (cond
   ((null node) nil)
   ((memq (tl-aldor-lnt-kind node) '(tok toks))
    (car (last (tl-aldor-lnt-tokens node))))
   (t (cl-loop for child in (reverse (tl-aldor-lnt-children node))
               thereis (tl-aldor-linear--last-token child)))))

(defun tl-aldor-linear--blank-p (node)
  "Return non-nil when NODE holds no token."
  (null (tl-aldor-linear--first-token node)))

(defun tl-aldor-linear--doc-only-p (node)
  "Return non-nil when NODE holds only documentation tokens.
The reference `linIsCom' treats such a line like a comment line, so it
does not force a `#backset' before the next line."
  (let ((tokens (tl-aldor-linear--tokens node)))
    (and tokens
         (cl-every (lambda (token)
                     (memq (tl-aldor-token-kind token) '(predoc postdoc)))
                   tokens))))

(defun tl-aldor-linear--append-child (node child)
  "Append CHILD to the children of NODE, flattening a chain of siblings.
Flattening keeps `tl-aldor-linear--rules' shallow for very long piles,
where a left-nested tree would otherwise exhaust `max-lisp-eval-depth'."
  (setf (tl-aldor-lnt-children node)
        (append (tl-aldor-lnt-children node) (list child)))
  node)

(defun tl-aldor-linear--concat (left right)
  "Return the concatenation of LEFT and RIGHT."
  (cond ((null left) right)
        ((null right) left)
        ((eq (tl-aldor-lnt-kind left) 'nodes)
         (tl-aldor-linear--append-child left right))
        (t (tl-aldor-linear--make-nodes
            (list left right)
            (tl-aldor-lnt-indent left)))))

(defun tl-aldor-linear--separate (left text right)
  "Return LEFT, a marker spelled TEXT, and RIGHT as one node."
  (let ((marker (tl-aldor-linear--tok-node
                 (tl-aldor-linear--keyword-token
                  (tl-aldor-linear--last-token left) text))))
    (if (eq (tl-aldor-lnt-kind left) 'nodes)
        (progn
          (tl-aldor-linear--append-child left marker)
          (tl-aldor-linear--append-child left right))
      (tl-aldor-linear--make-nodes (list left marker right)
                                   (tl-aldor-lnt-indent left)))))

(defun tl-aldor-linear--wrap (open node close)
  "Return NODE surrounded by marker tokens OPEN and CLOSE."
  (let ((first (tl-aldor-linear--first-token node))
        (last (tl-aldor-linear--last-token node)))
    (tl-aldor-linear--make-nodes
     (list (tl-aldor-linear--tok-node
            (tl-aldor-linear--keyword-token first open))
           node
           (tl-aldor-linear--tok-node
            (tl-aldor-linear--keyword-token last close)))
     (tl-aldor-lnt-indent node))))

;;; The piling rules

(defun tl-aldor-linear--is-opener-p (token)
  "Return non-nil when TOKEN opens an enclosure."
  (and (eq (tl-aldor-token-kind token) 'op)
       (member (tl-aldor-token-text token) tl-aldor-linear--openers)))

(defun tl-aldor-linear--backset-required-p (context left right)
  "Return non-nil when a backset belongs between LEFT and RIGHT.
CONTEXT is the enclosing line, used by the reference algorithm."
  (ignore context)
  (let ((token1 (tl-aldor-linear--last-token left))
        (token2 (tl-aldor-linear--first-token right)))
    (cond
     ((or (tl-aldor-linear--blank-p left) (tl-aldor-linear--blank-p right))
      nil)
     ((tl-aldor-linear--doc-only-p left) nil)
     ((or (null token1) (null token2)) t)
     ((or (equal (tl-aldor-token-text token1) ",")
          (tl-aldor-linear--is-opener-p token1))
      nil)
     ((and (memq (tl-aldor-token-kind token2) '(kw op))
           (or (member (tl-aldor-token-text token2)
                       tl-aldor-linear--followers)
               (member (tl-aldor-token-text token2)
                       tl-aldor-linear--closers)))
      nil)
     (t t))))

(defun tl-aldor-linear--pile-required-p (context node)
  "Return non-nil when NODE must be a block after CONTEXT."
  (ignore node)
  (let ((token (tl-aldor-linear--last-token context)))
    (and token
         (eq (tl-aldor-token-kind token) 'kw)
         (member (tl-aldor-token-text token)
                 tl-aldor-linear--pile-prefixes))))

(defun tl-aldor-linear--join-up (context lines)
  "Return the joined node of LINES, a list at one indentation.
CONTEXT is the enclosing line."
  (if (null lines)
      (tl-aldor-linear--make-nodes nil 0)
    (let ((node (car lines))
          (had-backset nil))
      (while (cdr lines)
        (let ((next (cadr lines)))
          (if (tl-aldor-linear--backset-required-p context (car lines) next)
              (progn
                (setq had-backset t)
                (setq node (tl-aldor-linear--separate node "#backset" next)))
            (setq node (tl-aldor-linear--concat node next))))
        (setq lines (cdr lines)))
      (if (or had-backset
              (tl-aldor-linear--pile-required-p context node))
          (tl-aldor-linear--wrap "#settab" node "#backtab")
        node))))

(defun tl-aldor-linear--pile-body (context pile is-ie)
  "Pile the children of PILE from IS-IE's range.
IS-IE is a cons of the start and end indices into PILE's children.
CONTEXT is the enclosing line.  The indices are advanced as children
are consumed, as in the reference `lin2DRulesPile0'."
  (let* ((children (tl-aldor-lnt-children pile))
         (indent (and (<= (car is-ie) (cdr is-ie))
                      (tl-aldor-lnt-indent (nth (car is-ie) children))))
         (sofar nil)
         (done nil))
    (if (> (car is-ie) (cdr is-ie))
        (tl-aldor-linear--make-nodes nil 0)
      (while (and (<= (car is-ie) (cdr is-ie)) (not done))
        (let* ((line (nth (car is-ie) children))
               (line-indent (tl-aldor-lnt-indent line)))
          (cond
           ((or (tl-aldor-linear--blank-p line) (= line-indent -1))
            (setcar is-ie (1+ (car is-ie)))
            (push line sofar))
           ((< line-indent indent)
            (setq done t))
           ((= line-indent indent)
            (setcar is-ie (1+ (car is-ie)))
            (push line sofar))
           (t
            ;; The range still points at the more indented line, which
            ;; the recursive call consumes.
            (setcar sofar
                    (tl-aldor-linear--pile-body (car sofar) pile is-ie))))))
      (tl-aldor-linear--concat
       context
       (tl-aldor-linear--join-up context (nreverse sofar))))))

(defun tl-aldor-linear--rules-pile (pile)
  "Apply the piling rules to PILE and return the resulting node."
  (let* ((children (tl-aldor-lnt-children pile))
         (count (length children))
         (has-starter (and (> count 0)
                           (tl-aldor-linear--marker-p (nth 0 children) "#pile")))
         (has-ender (and (> count 0)
                         (tl-aldor-linear--marker-p
                          (nth (1- count) children) "#endpile")))
         (range (cons (if has-starter 1 0)
                      (if (and has-starter has-ender)
                          (- count 2)
                        (1- count))))
         (result (tl-aldor-linear--pile-body nil pile range)))
    (while (<= (car range) (cdr range))
      (setq result (tl-aldor-linear--pile-body result pile range)))
    result))

(defun tl-aldor-linear--rules (node)
  "Apply the piling rules recursively to NODE and return the result."
  (pcase (tl-aldor-lnt-kind node)
    ('nodes
     (setf (tl-aldor-lnt-children node)
           (mapcar #'tl-aldor-linear--rules
                   (tl-aldor-lnt-children node)))
     node)
    ('pile
     (setf (tl-aldor-lnt-children node)
           (mapcar #'tl-aldor-linear--rules
                   (tl-aldor-lnt-children node)))
     (tl-aldor-linear--rules-pile node))
    (_ node)))

;;; Emission

(defun tl-aldor-linear--tokens (node)
  "Return the tokens of NODE in order."
  (cond
   ((null node) nil)
   ((memq (tl-aldor-lnt-kind node) '(tok toks))
    (tl-aldor-lnt-tokens node))
   (t (apply #'append
             (mapcar #'tl-aldor-linear--tokens
                     (tl-aldor-lnt-children node))))))

(defun tl-aldor-apply-layout (tokens)
  "Return TOKENS with pile indentation replaced by layout markers.
TOKENS is a vector of lexer tokens.  A token stream without `#pile'
is returned unchanged."
  (if (not (cl-some #'tl-aldor-linear--pile-start-p (append tokens nil)))
      tokens
    (let* ((list (append tokens nil))
           (last (car (last list)))
           (eof (and last (eq (tl-aldor-token-kind last) 'eof) last))
           (body (if eof (butlast list) list))
           (tree (tl-aldor-linear--rules
                  (tl-aldor-linear--from-tokens (vconcat body)))))
      (vconcat (append (tl-aldor-linear--tokens tree)
                       (and eof (list eof)))))))

(provide 'termlisp-aldor-linear)
;;; termlisp-aldor-linear.el ends here
