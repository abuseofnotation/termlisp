;;; termlisp-aldor-parse.el --- Recursive-descent parser for Aldor -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; A recursive-descent parser for the Aldor source language.  It
;; follows the reference grammar (`axl_y.yt') closely enough to build
;; the same unannotated abstract syntax the compiler writes with
;; `-Fap': a definition `f(x: Integer): Integer == x + 1' becomes
;;
;;   (Define (Declare f (Apply -> (Declare x Integer) Integer))
;;           (Lambda (Comma (Declare x Integer)) Integer
;;                   (Label f (Apply + x \1))))
;;
;; The parser starts from the token vector of `tl-aldor-lexer'.  An
;; `Id' node carries its name and source position (the shape
;; `tl-abn-id' builds), while every other node is a plain ABN node.
;; `tl-aldor-parse-sexpr' erases the annotations and returns the
;; s-expression shape that `aldor -Fap' writes, which the test suite
;; uses as an oracle.
;;
;; The expression layers mirror the grammar: `and'/`or', relations,
;; segments, additive, quotient, multiplicative, power, coercions,
;; arrows (both `+->' and the packed `+->*'), qualification,
;; `with'/`add' and finally application.
;;
;; Pile mode (`#pile') is resolved before this pass by the linear
;; layout (`termlisp-aldor-linear'); macros and imports are normalised
;; afterwards by `termlisp-aldor-macro' and `termlisp-aldor-scope'.
;; This pass therefore sees ordinary, already-indented item lists.

;;; Code:

(require 'cl-lib)
(require 'termlisp-base)
(require 'termlisp-source)
(require 'termlisp-abn)
(require 'termlisp-aldor-lexer)
(require 'termlisp-aldor-linear)
(require 'termlisp-aldor-macro)

;;; Parser state

(cl-defstruct (tl-aldor-parser (:constructor tl-aldor-parser--make)
                               (:copier nil))
  "A cursor over a vector of Aldor tokens."
  (tokens [] :documentation "Vector of tokens, ending in an `eof' token.")
  (index 0 :documentation "Index of the next token to read."))

(defconst tl-aldor-parse--plus-ops '("+" "-" "+-")
  "Additive operator spellings.")

(defconst tl-aldor-parse--quotient-ops '("mod" "quo" "rem" "exquo")
  "Quotient operator keywords.")

(defconst tl-aldor-parse--times-ops '("*" "/" "\\")
  "Multiplicative operator spellings.")

(defconst tl-aldor-parse--power-ops '("**" "^")
  "Power operator spellings.")

(defconst tl-aldor-parse--relation-ops
  '("=" "~=" "^=" ">=" ">" ">>" "<=" "<" "<<" "is" "isnt" "case")
  "Relation operator spellings and keywords.")

(defconst tl-aldor-parse--arrow-ops '("->" "<-" "->*")
  "Arrow operator spellings.")

(defconst tl-aldor-parse--lattice-ops '("/\\" "\\/")
  "Lattice operator spellings.")

(defconst tl-aldor-parse--flow-keywords
  '("repeat" "try" "select" "do" "delay" "ref" "generate" "xgenerate"
    "assert" "iterate" "break" "return" "yield" "throw" "except"
    "goto" "never")
  "Keywords that introduce a flow statement.")

(defconst tl-aldor-parse--declaration-keywords
  '("macro" "extend" "local" "free" "fluid" "default" "define" "fix"
    "inline" "import" "export")
  "Keywords that introduce a declaration.")

(defconst tl-aldor-parse--iterator-keywords '("for" "xfor" "while")
  "Keywords that introduce an iterator.")

;;; Token access

(defun tl-aldor-parse--token (parser &optional offset)
  "Return PARSER's token OFFSET places ahead (zero by default)."
  (let ((index (+ (tl-aldor-parser-index parser) (or offset 0)))
        (tokens (tl-aldor-parser-tokens parser)))
    (if (< index (length tokens))
        (aref tokens index)
      (aref tokens (1- (length tokens))))))

(defun tl-aldor-parse--kind (parser &optional offset)
  "Return the kind of PARSER's token OFFSET places ahead."
  (tl-aldor-token-kind (tl-aldor-parse--token parser offset)))

(defun tl-aldor-parse--text (parser &optional offset)
  "Return the spelling of PARSER's token OFFSET places ahead."
  (tl-aldor-token-text (tl-aldor-parse--token parser offset)))

(defun tl-aldor-parse--eof-p (parser)
  "Return non-nil when PARSER has reached the end of its tokens."
  (eq (tl-aldor-parse--kind parser) 'eof))

(defun tl-aldor-parse--at-op-p (parser text &optional offset)
  "Return non-nil when PARSER's token OFFSET is the operator TEXT."
  (and (eq (tl-aldor-parse--kind parser offset) 'op)
       (equal (tl-aldor-parse--text parser offset) text)))

(defun tl-aldor-parse--at-kw-p (parser text &optional offset)
  "Return non-nil when PARSER's token OFFSET is the keyword TEXT."
  (and (eq (tl-aldor-parse--kind parser offset) 'kw)
       (equal (tl-aldor-parse--text parser offset) text)))

(defun tl-aldor-parse--at-id-p (parser &optional offset)
  "Return non-nil when PARSER's token OFFSET is an identifier."
  (eq (tl-aldor-parse--kind parser offset) 'id))

(defun tl-aldor-parse--at-doc-p (parser kind &optional offset)
  "Return non-nil when PARSER's token OFFSET is a doc token of KIND."
  (eq (tl-aldor-parse--kind parser offset) kind))

(defun tl-aldor-parse--advance (parser)
  "Return PARSER's current token and advance past it."
  (let ((token (tl-aldor-parse--token parser)))
    (unless (eq (tl-aldor-token-kind token) 'eof)
      (cl-incf (tl-aldor-parser-index parser)))
    token))

(defun tl-aldor-parse--error (parser format-string &rest args)
  "Signal a parse error at PARSER's current token.
FORMAT-STRING and ARGS are passed to `format'."
  (let ((start (tl-aldor-token-start (tl-aldor-parse--token parser))))
    (signal 'termlisp-parse-error
            (list (format "Parse error at %s: %s"
                          (if start
                              (tl-source-position-string start)
                            "<unknown>")
                          (apply #'format format-string args))))))

(defun tl-aldor-parse--expect-op (parser text)
  "Consume the operator TEXT from PARSER or signal an error."
  (if (tl-aldor-parse--at-op-p parser text)
      (tl-aldor-parse--advance parser)
    (tl-aldor-parse--error parser "expected `%s', got `%s'" text
                           (tl-aldor-parse--text parser))))

(defun tl-aldor-parse--expect-kw (parser text)
  "Consume the keyword TEXT from PARSER or signal an error."
  (if (tl-aldor-parse--at-kw-p parser text)
      (tl-aldor-parse--advance parser)
    (tl-aldor-parse--error parser "expected `%s', got `%s'" text
                           (tl-aldor-parse--text parser))))

(defun tl-aldor-parse--at-sys-p (parser text &optional offset)
  "Return non-nil when PARSER's token OFFSET is the marker TEXT."
  (and (eq (tl-aldor-parse--kind parser offset) 'sys)
       (equal (tl-aldor-parse--text parser offset) text)))

(defun tl-aldor-parse--expect-sys (parser text)
  "Consume the layout marker TEXT from PARSER or signal an error."
  (if (tl-aldor-parse--at-sys-p parser text)
      (tl-aldor-parse--advance parser)
    (tl-aldor-parse--error parser "expected `%s', got `%s'" text
                           (tl-aldor-parse--text parser))))

;;; Token classification

(defun tl-aldor-parse--atom-start-p (parser &optional offset)
  "Return non-nil when PARSER's token OFFSET can start an atom."
  (let ((kind (tl-aldor-parse--kind parser offset)))
    (or (memq kind '(id int float string))
        (and (eq kind 'op)
             (member (tl-aldor-parse--text parser offset) '("#" "~"))))))

(defun tl-aldor-parse--enclosure-start-p (parser &optional offset)
  "Return non-nil when PARSER's token OFFSET opens an enclosure."
  (let ((kind (tl-aldor-parse--kind parser offset)))
    (and (eq kind 'op)
         (member (tl-aldor-parse--text parser offset) '("(" "[" "'")))))

(defun tl-aldor-parse--at-block-p (parser &optional offset)
  "Return non-nil when PARSER's token OFFSET opens a block."
  (or (tl-aldor-parse--at-op-p parser "{" offset)
      (tl-aldor-parse--at-sys-p parser "#settab" offset)))

(defun tl-aldor-parse--block-enclosure-start-p (parser &optional offset)
  "Return non-nil when PARSER's token OFFSET opens an enclosure or block."
  (or (tl-aldor-parse--enclosure-start-p parser offset)
      (tl-aldor-parse--at-block-p parser offset)))

(defun tl-aldor-parse--starts-expression-p (parser &optional offset)
  "Return non-nil when PARSER's token OFFSET can start an expression."
  (or (tl-aldor-parse--atom-start-p parser offset)
      (tl-aldor-parse--enclosure-start-p parser offset)
      (tl-aldor-parse--at-kw-p parser "not" offset)))

(defun tl-aldor-parse--starts-jright-atom-p (parser &optional offset)
  "Return non-nil when PARSER's token OFFSET starts a right atom."
  (or (tl-aldor-parse--atom-start-p parser offset)
      (tl-aldor-parse--at-kw-p parser "not" offset)))

(defun tl-aldor-parse--skip-molecule (parser offset)
  "Return the offset just past the Molecule at OFFSET, or nil.
A Molecule is an atom or an enclosure; this is a lookahead used to
decide whether an operator is a prefix or a bare name."
  (cond
   ((tl-aldor-parse--atom-start-p parser offset) (1+ offset))
   ((tl-aldor-parse--enclosure-start-p parser offset)
    (let ((stack nil)
          (index offset)
          (done nil))
      (while (and (not done)
                  (not (eq (tl-aldor-parse--kind parser index) 'eof)))
        (let ((text (tl-aldor-parse--text parser index)))
          (cond
           ((member text '("(" "[" "'"))
            (push (cond ((equal text "(") ")")
                        ((equal text "[") "]")
                        (t "'"))
                  stack))
           ((member text '(")" "]" "'"))
            (when (and stack (equal text (car stack)))
              (pop stack)
              (when (null stack) (setq done t))))))
        (setq index (1+ index)))
      (and done index)))
   (t nil)))

(defun tl-aldor-parse--prefix-operand-p (parser)
  "Return non-nil when the operator at PARSER has an operand.
The operator may be qualified, as in `-$R(x)'; the qualifier is
skipped before deciding.  `<$T' alone is a bare (qualified) name."
  (let ((offset 1)
        (ok t))
    (while (and ok (tl-aldor-parse--at-op-p parser "$" offset))
      (let ((next (tl-aldor-parse--skip-molecule parser (1+ offset))))
        (if next
            (setq offset next)
          (setq ok nil))))
    (and ok (tl-aldor-parse--starts-expression-p parser offset))))

(defun tl-aldor-parse--member-op-p (parser texts &optional offset)
  "Return non-nil when PARSER's token OFFSET is an operator in TEXTS."
  (and (eq (tl-aldor-parse--kind parser offset) 'op)
       (member (tl-aldor-parse--text parser offset) texts)))

(defun tl-aldor-parse--member-kw-p (parser texts &optional offset)
  "Return non-nil when PARSER's token OFFSET is a keyword in TEXTS."
  (and (eq (tl-aldor-parse--kind parser offset) 'kw)
       (member (tl-aldor-parse--text parser offset) texts)))

(defun tl-aldor-parse--relation-p (parser &optional offset)
  "Return non-nil when PARSER's token OFFSET is a relation operator."
  (or (tl-aldor-parse--member-op-p parser tl-aldor-parse--relation-ops offset)
      (tl-aldor-parse--member-kw-p parser tl-aldor-parse--relation-ops offset)))

(defconst tl-aldor-parse--operator-spellings
  (append tl-aldor-parse--arrow-ops
          tl-aldor-parse--lattice-ops
          tl-aldor-parse--relation-ops
          '(".." "by")
          tl-aldor-parse--plus-ops
          tl-aldor-parse--quotient-ops
          tl-aldor-parse--times-ops
          tl-aldor-parse--power-ops)
  "Spellings that the grammar treats as an `Op'.")

(defun tl-aldor-parse--operator-name-p (parser &optional offset)
  "Return non-nil when PARSER's token OFFSET spells a grammar `Op'."
  (let ((kind (tl-aldor-parse--kind parser offset))
        (text (tl-aldor-parse--text parser offset)))
    (and (memq kind '(op kw))
         (member text tl-aldor-parse--operator-spellings))))

;;; ABN construction

(defun tl-aldor-parse--node (tag &rest args)
  "Return an ABN node TAG with ARGS."
  (apply #'tl-abn-node tag args))

(defun tl-aldor-parse--id-from-token (token)
  "Return an Id node for TOKEN, annotated with its position."
  (tl-abn-id (intern (tl-aldor-token-text token))
             (tl-aldor-token-start token)))

(defun tl-aldor-parse--named-id (parser name)
  "Return an Id node named NAME at PARSER's current position."
  (tl-abn-id name (tl-aldor-token-start (tl-aldor-parse--token parser))))

(defun tl-aldor-parse--name (parser)
  "Consume a name (identifier or operator) from PARSER and return its Id."
  (let ((token (tl-aldor-parse--token parser)))
    (if (memq (tl-aldor-token-kind token) '(id op kw))
        (progn (tl-aldor-parse--advance parser)
               (tl-aldor-parse--id-from-token token))
      (tl-aldor-parse--error parser "expected a name, got `%s'"
                             (tl-aldor-token-text token)))))

(defun tl-aldor-parse--apply (op args)
  "Return an Apply node of OP to ARGS, splicing a single Comma argument.
This is the normalised application shape: `(Apply f a b)' rather than
`(Apply f (Comma a b))'."
  (if (and (= (length args) 1) (tl-abn-node-p (car args) 'Comma))
      (apply #'tl-aldor-parse--node 'Apply op (cdr (car args)))
    (apply #'tl-aldor-parse--node 'Apply op args)))

(defun tl-aldor-parse--comma-node (items)
  "Return a Comma node of ITEMS, or the single item when there is one."
  (cond ((null items) (tl-aldor-parse--node 'Comma))
        ((null (cdr items)) (car items))
        (t (apply #'tl-aldor-parse--node 'Comma items))))

(defun tl-aldor-parse--test (node)
  "Return NODE wrapped in a Test node."
  (tl-aldor-parse--node 'Test node))

(defun tl-aldor-parse--document (node doc)
  "Return NODE wrapped in a Documented node carrying DOC, or NODE.
DOC is a DocText node or nil, mirroring `abNewDocumented'."
  (if doc
      (tl-aldor-parse--node 'Documented node doc)
    node))

(defun tl-aldor-parse--doc-list (parser kind)
  "Consume the KIND doc tokens at PARSER and return a DocText, or nil.
KIND is `predoc' or `postdoc'.  Consecutive doc lines merge with a
trailing newline per line, as `docNewFrList' does."
  (let ((texts nil))
    (while (tl-aldor-parse--at-doc-p parser kind)
      (push (concat (tl-aldor-parse--text parser) "\n") texts)
      (tl-aldor-parse--advance parser))
    (when texts
      (tl-aldor-parse--node 'DocText (apply #'concat (nreverse texts))))))

;;; Top-level structure

(defun tl-aldor-parse--labeled-item (parser)
  "Parse one Labeled item and its separator from PARSER.
Return a cons whose car is the item and whose cdr is non-nil when a
semicolon followed it.  Documents before and after the item are
attached exactly as `abnDocumented' expects."
  (let* ((pre (tl-aldor-parse--doc-list parser 'predoc))
         (item (tl-aldor-parse--labeled parser))
         (post (tl-aldor-parse--doc-list parser 'postdoc))
         (item (tl-aldor-parse--document item pre))
         (item (tl-aldor-parse--document item post))
         (semicolon (tl-aldor-parse--at-op-p parser ";")))
    (when semicolon
      (tl-aldor-parse--advance parser)
      ;; `CurlyContentA' allows one more post-document after the
      ;; semicolon, in addition to `CurlyContentB's post-document.
      (setq item (tl-aldor-parse--document
                  item (tl-aldor-parse--doc-list parser 'postdoc))))
    (cons item semicolon)))

(defun tl-aldor-parse--sequence-of (items empty)
  "Return ITEMS as one node, honouring EMPTY for an empty sequence."
  (cond ((null items)
         (if empty
             (tl-aldor-parse--node 'Sequence)
           (tl-aldor-parse--node 'Nothing)))
        ((null (cdr items)) (car items))
        (t (apply #'tl-aldor-parse--node 'Sequence items))))

(defun tl-aldor-parse--labeled-sequence (parser terminator empty)
  "Parse Labeled TERMINATOR items from PARSER.
TERMINATOR is an operator spelling that ends the sequence, or nil for
end of input.  When EMPTY is non-nil an empty sequence is the node
`(Sequence)'; otherwise it is `(Nothing)'."
  (let ((items nil)
        (done nil))
    (while (not done)
      (cond
       ((tl-aldor-parse--eof-p parser) (setq done t))
       ((and terminator (tl-aldor-parse--at-op-p parser terminator))
        (setq done t))
       (t
        (let ((entry (tl-aldor-parse--labeled-item parser)))
          (push (car entry) items)
          (unless (cdr entry) (setq done t))))))
    (tl-aldor-parse--sequence-of (nreverse items) empty)))

(defun tl-aldor-parse--bracket-delta (token)
  "Return the nesting change caused by TOKEN."
  (pcase (tl-aldor-token-kind token)
    ('op (pcase (tl-aldor-token-text token)
           ((or "(" "[" "{") 1)
           ((or ")" "]" "}") -1)
           (_ 0)))
    ('sys (pcase (tl-aldor-token-text token)
            ("#settab" 1)
            ("#backtab" -1)
            (_ 0)))
    (_ 0)))

(defun tl-aldor-parse--depth-from (parser start)
  "Return the bracket depth between token START and PARSER's position."
  (let ((depth 0)
        (tokens (tl-aldor-parser-tokens parser))
        (i start))
    (while (< i (tl-aldor-parser-index parser))
      (setq depth (max 0 (+ depth
                            (tl-aldor-parse--bracket-delta (aref tokens i)))))
      (setq i (1+ i)))
    depth))

(defun tl-aldor-parse--recover (parser start)
  "Skip PARSER past the failed item that began at token START.
The depth seen from START tells a top-level semicolon from one inside
the braces or pile that the failed item opened."
  (let ((depth (tl-aldor-parse--depth-from parser start))
        (done nil))
    (while (not done)
      (cond
       ((tl-aldor-parse--eof-p parser) (setq done t))
       ((and (zerop depth) (tl-aldor-parse--at-op-p parser ";"))
        (tl-aldor-parse--advance parser)
        (setq done t))
       ((and (zerop depth) (tl-aldor-parse--at-sys-p parser "#backtab"))
        (setq done t))
       (t
        (let ((token (tl-aldor-parse--token parser)))
          (setq depth (max 0 (+ depth
                                (tl-aldor-parse--bracket-delta token))))
          (tl-aldor-parse--advance parser)))))))

(defun tl-aldor-parse-errors (string &optional file)
  "Parse STRING as an Aldor program, collecting top-level errors.
Return (TREE ERRORS): TREE is the recovered annotated tree, built from
the items that parsed, and ERRORS is a list of messages in source
order.  Each message carries `FILE:LINE:COLUMN', the expected token
and the token actually found, because it goes through
`tl-aldor-parse--error'.  A lexer or preprocessor failure still
signals, since recovery only has tokens to work with."
  (let* ((tokens (tl-aldor-parse--layout (tl-aldor-tokenize string file)))
         (parser (tl-aldor-parser--make :tokens tokens))
         (items nil)
         (errors nil)
         (done nil))
    (while (not done)
      (cond
       ((tl-aldor-parse--eof-p parser) (setq done t))
       ((tl-aldor-parse--at-sys-p parser "#backtab")
        (tl-aldor-parse--advance parser))
       (t
        (let ((start (tl-aldor-parser-index parser)))
          (condition-case err
              (let ((entry (tl-aldor-parse--labeled-item parser)))
                (push (car entry) items)
                ;; The reference grammar ends a top-level program at an
                ;; item without a semicolon, as `labeled-sequence' does.
                (unless (cdr entry) (setq done t)))
            (termlisp-parse-error
             (push (error-message-string err) errors)
             (when (= (tl-aldor-parser-index parser) start)
               ;; The failure was at the very first token; consume it so
               ;; recovery always makes progress.
               (tl-aldor-parse--advance parser))
             (tl-aldor-parse--recover parser start)))))))
    (list (tl-aldor-parse--normalize
           (tl-aldor-parse--sequence-of (nreverse items) t))
          (nreverse errors))))

(defun tl-aldor-parse--starts-labeled-p (parser &optional offset)
  "Return non-nil when PARSER's token OFFSET can start a Labeled item."
  (or (tl-aldor-parse--at-op-p parser "@" offset)
      (tl-aldor-parse--member-kw-p parser
                                   tl-aldor-parse--declaration-keywords
                                   offset)
      (tl-aldor-parse--at-kw-p parser "with" offset)
      (tl-aldor-parse--at-kw-p parser "add" offset)
      (tl-aldor-parse--at-kw-p parser "if" offset)
      (tl-aldor-parse--member-kw-p parser tl-aldor-parse--flow-keywords offset)
      (tl-aldor-parse--member-kw-p parser tl-aldor-parse--iterator-keywords offset)
      (tl-aldor-parse--starts-expression-p parser offset)
      (tl-aldor-parse--at-op-p parser "{" offset)
      (tl-aldor-parse--at-sys-p parser "#settab" offset)))

(defun tl-aldor-parse--labeled (parser)
  "Parse one Labeled item from PARSER."
  (cond
   ((tl-aldor-parse--at-op-p parser "@")
    (tl-aldor-parse--advance parser)
    (let ((atom (tl-aldor-parse--atom parser)))
      (tl-aldor-parse--node
       'Label atom
       (if (tl-aldor-parse--starts-labeled-p parser)
           (tl-aldor-parse--labeled parser)
         (tl-aldor-parse--node 'Nothing)))))
   ((tl-aldor-parse--member-kw-p parser tl-aldor-parse--declaration-keywords)
    (tl-aldor-parse--declaration parser))
   (t (tl-aldor-parse--comma parser))))

(defun tl-aldor-parse--comma (parser)
  "Parse a comma-separated list of CommaItems from PARSER."
  (let ((items (list (tl-aldor-parse--comma-item parser))))
    (while (tl-aldor-parse--at-op-p parser ",")
      (tl-aldor-parse--advance parser)
      (push (tl-aldor-parse--comma-item parser) items))
    (tl-aldor-parse--comma-node (nreverse items))))

(defun tl-aldor-parse--comma-item (parser)
  "Parse one CommaItem from PARSER, including a trailing `where'."
  (let ((node (tl-aldor-parse--binding parser)))
    (if (tl-aldor-parse--at-kw-p parser "where")
        (progn
          (tl-aldor-parse--advance parser)
          (tl-aldor-parse--node 'Where (tl-aldor-parse--comma-item parser) node))
      node)))

;;; Declarations

(defun tl-aldor-parse--decl-part (parser)
  "Parse a DeclPart from PARSER, returning a Type or Hide node.
Return Nothing when there is no declaration part."
  (cond
   ((tl-aldor-parse--at-op-p parser ":")
    (tl-aldor-parse--advance parser)
    (tl-aldor-parse--type parser))
   ((tl-aldor-parse--at-op-p parser ":*")
    (tl-aldor-parse--advance parser)
    (tl-aldor-parse--node 'Hide (tl-aldor-parse--type parser)))
   (t (tl-aldor-parse--node 'Nothing))))

(defun tl-aldor-parse--sig (parser)
  "Parse a Sig (a declaration binding or a block) from PARSER.
`InfixedExprsDecl' lets one declaration part cover a comma-separated
list of names, so `a, b: T' becomes `(Declare (Comma a b) T)'."
  (if (tl-aldor-parse--at-block-p parser)
      (tl-aldor-parse--block parser)
    (let* ((lhs (tl-aldor-parse--infixed-expr-list parser))
           (type (tl-aldor-parse--decl-part parser))
           (lhs (if (tl-abn-node-p type 'Nothing)
                    lhs
                  (tl-aldor-parse--node 'Declare lhs type))))
      (tl-aldor-parse--binding-suffix parser lhs))))

(defun tl-aldor-parse--optional-sig (parser)
  "Parse an optional Sig from PARSER."
  (if (or (tl-aldor-parse--at-kw-p parser "from")
          (tl-aldor-parse--at-kw-p parser "to")
          (tl-aldor-parse--at-op-p parser ";")
          (tl-aldor-parse--at-op-p parser "}")
          (tl-aldor-parse--at-op-p parser ")")
          (tl-aldor-parse--eof-p parser))
      (tl-aldor-parse--node 'Nothing)
    (tl-aldor-parse--sig parser)))

(defun tl-aldor-parse--infixed-expr-list (parser)
  "Parse a comma-separated list of InfixedExpr expressions from PARSER.
Unlike `tl-aldor-parse--infixed-list', each item excludes the
declaration part, which `InfixedExprsDecl' applies to the whole list."
  (let ((items (list (tl-aldor-parse--infixed-expr parser))))
    (while (tl-aldor-parse--at-op-p parser ",")
      (tl-aldor-parse--advance parser)
      (push (tl-aldor-parse--infixed-expr parser) items))
    (tl-aldor-parse--comma-node (nreverse items))))

(defun tl-aldor-parse--infixed-list (parser)
  "Parse a comma-separated list of Infixed expressions from PARSER."
  (let ((items (list (tl-aldor-parse--infixed parser))))
    (while (tl-aldor-parse--at-op-p parser ",")
      (tl-aldor-parse--advance parser)
      (push (tl-aldor-parse--infixed parser) items))
    (tl-aldor-parse--comma-node (nreverse items))))

(defun tl-aldor-parse--optional-from (parser)
  "Parse an optional `from' part of a declaration from PARSER."
  (if (tl-aldor-parse--at-kw-p parser "from")
      (progn
        (tl-aldor-parse--advance parser)
        (tl-aldor-parse--infixed-list parser))
    (tl-aldor-parse--node 'Nothing)))

(defun tl-aldor-parse--declaration-with (what)
  "Wrap WHAT the way `abnWith' leaves an inline, import or export body.
The abnormal pass first gives a non-`With' body the shape `(With ()
WHAT)', then moves a bare identifier or application into the base, so
`inline f' becomes `(With f ())' while `inline x: Integer' stays
`(With () (Declare x Integer))'."
  (cond
   ((memq (car what) '(With Nothing)) what)
   ((memq (car what) '(Id Apply))
    (tl-aldor-parse--node 'With what (tl-aldor-parse--node 'Nothing)))
   (t
    (tl-aldor-parse--node 'With (tl-aldor-parse--node 'Nothing) what))))

(defun tl-aldor-parse--split-origin (origin)
  "Return ORIGIN as a list of import/export origins.
`abn0ImportSeq' and `abnExport' split a Comma or Sequence origin into
one declaration per item."
  (if (and (consp origin) (memq (car origin) '(Comma Sequence)))
      (cdr origin)
    (list origin)))

(defun tl-aldor-parse--with-within (what)
  "Return the body of WHAT, removing a `With' wrapper as `abn0Import' does."
  (if (tl-abn-node-p what 'With) (nth 2 what) what))

(defun tl-aldor-parse--origin-name (origin)
  "Return the name of ORIGIN when it is an Id, or nil."
  (and (consp origin) (eq (car origin) 'Id)
       (tl-aldor-parse--id-name origin)))

(defun tl-aldor-parse--foreign-arg (origin)
  "Return the single argument of a `Foreign' ORIGIN, or Nothing."
  (let ((args (cddr origin)))
    (if (= (length args) 1) (car args)
      (tl-aldor-parse--node 'Nothing))))

(defun tl-aldor-parse--normalise-import-one (what origin)
  "Normalise one import of WHAT from ORIGIN.
`abnImport' turns imports from Foreign and Builtin into the dedicated
nodes; every other origin stays an Import."
  (let ((name (tl-aldor-parse--origin-name origin))
        (within (tl-aldor-parse--with-within what)))
    (cond
     ((eq name 'Builtin)
      (tl-aldor-parse--node 'Builtin within))
     ((eq name 'Foreign)
      (tl-aldor-parse--node 'ForeignImport within
                            (tl-aldor-parse--node 'Nothing)))
     ((and (tl-abn-node-p origin 'Apply)
           (eq (tl-aldor-parse--id-name (nth 1 origin)) 'Foreign))
      (tl-aldor-parse--node 'ForeignImport within
                            (tl-aldor-parse--foreign-arg origin)))
     (t
      (tl-aldor-parse--node 'Import what origin)))))

(defun tl-aldor-parse--normalise-import (what origin)
  "Return the `abnImport' normal form of WHAT from ORIGIN.
A comma-separated origin becomes a Sequence of imports, and Foreign or
Builtin select their own node kinds."
  (let ((origins (tl-aldor-parse--split-origin origin)))
    (if (cdr origins)
        (apply #'tl-aldor-parse--node 'Sequence
               (mapcar (lambda (one)
                         (tl-aldor-parse--normalise-import-one what one))
                       origins))
      (tl-aldor-parse--normalise-import-one what (car origins)))))

(defun tl-aldor-parse--normalise-inline (what origin)
  "Return the `abnInline' normal form of WHAT from ORIGIN."
  (let ((origins (tl-aldor-parse--split-origin origin)))
    (if (cdr origins)
        (apply #'tl-aldor-parse--node 'Sequence
               (mapcar (lambda (one)
                         (tl-aldor-parse--node 'Inline what one))
                       origins))
      (tl-aldor-parse--node 'Inline what (car origins)))))

(defun tl-aldor-parse--sequence-items (node)
  "Return NODE as a list of sequence items.
A non-Sequence is one item, as `abn0SeqConcat' treats it."
  (if (tl-abn-node-p node 'Sequence) (cdr node) (list node)))

(defun tl-aldor-parse--sequence-node (items)
  "Return ITEMS as a Sequence node, preserving an empty sequence."
  (apply #'tl-aldor-parse--node 'Sequence items))

(defun tl-aldor-parse--with-flatten (node)
  "Flatten NODE's nested sequences and base-less With nodes.
This mirrors `abn0WithFlatten'."
  (if (not (tl-abn-node-p node 'Sequence))
      node
    (let ((items (mapcan
                  (lambda (item)
                    (cond
                     ((tl-abn-node-p item 'Sequence)
                      (cdr (tl-aldor-parse--with-flatten item)))
                     ((and (tl-abn-node-p item 'With)
                           (tl-abn-node-p (nth 1 item) 'Nothing))
                      (cdr (tl-aldor-parse--with-flatten (nth 2 item))))
                     (t (list item))))
                  (cdr node))))
      (if (equal items (cdr node))
          node
        (tl-aldor-parse--sequence-node items)))))

(defun tl-aldor-parse--join-p (node)
  "Return non-nil when NODE is an application of Join."
  (and (tl-abn-node-p node 'Apply)
       (eq (tl-aldor-parse--id-name (nth 1 node)) 'Join)))

(defun tl-aldor-parse--join-flatten (node)
  "Flatten nested Join applications in NODE."
  (apply #'tl-aldor-parse--node 'Apply
         (nth 1 node)
         (mapcan (lambda (arg)
                   (if (tl-aldor-parse--join-p arg)
                       (cdr (cdr (tl-aldor-parse--join-flatten arg)))
                     (list arg)))
                 (cddr node))))

(defun tl-aldor-parse--abn-equal (a b)
  "Return non-nil when A and B are equal abstract syntax.
Source positions are annotations, so two `Id' nodes are equal when
they name the same identifier, as `abEqual' decides."
  (cond
   ((and (consp a) (consp b)
         (eq (car a) 'Id) (eq (car b) 'Id))
    (equal (tl-aldor-parse--id-name a) (tl-aldor-parse--id-name b)))
   ((and (consp a) (consp b))
    (and (eq (car a) (car b))
         (= (length a) (length b))
         (cl-every #'tl-aldor-parse--abn-equal (cdr a) (cdr b))))
   (t (equal a b))))

(defun tl-aldor-parse--remove-duplicates (items)
  "Return ITEMS without later equal duplicates."
  (let ((seen nil) (out nil))
    (dolist (item items)
      (unless (cl-member item seen :test #'tl-aldor-parse--abn-equal)
        (push item seen)
        (push item out)))
    (nreverse out)))

(defun tl-aldor-parse--join-normalise (node)
  "Flatten and deduplicate NODE, then unwrap a nullary or unary Join."
  (let ((items (tl-aldor-parse--remove-duplicates
                (cl-remove-if (lambda (item)
                                (tl-abn-node-p item 'Nothing))
                              (cdr (cdr (tl-aldor-parse--join-flatten node)))))))
    (cond ((null items) (tl-aldor-parse--node 'Nothing))
          ((null (cdr items)) (car items))
          (t (apply #'tl-aldor-parse--node 'Apply (nth 1 node) items)))))

(defun tl-aldor-parse--cat-valued-p (node)
  "Return non-nil when NODE is category-valued, as `ab0IfIsCat' decides."
  (cond
   ((not (consp node)) nil)
   ((memq (car node) '(Id Apply Nothing)) t)
   ((eq (car node) 'If)
    (and (tl-aldor-parse--cat-valued-p (nth 2 node))
         (tl-aldor-parse--cat-valued-p (nth 3 node))))
   ((eq (car node) 'Sequence)
    (cl-every #'tl-aldor-parse--cat-valued-p (cdr node)))
   (t nil)))

(defun tl-aldor-parse--with-category-base (base within)
  "Move category values from WITHIN into BASE, as `abnWith' does.
Return (NEW-BASE . NEW-WITHIN)."
  (let ((base-items (if (tl-aldor-parse--join-p base)
                        (cddr base)
                      (if (tl-abn-node-p base 'Nothing) nil (list base))))
        (cats nil)
        (others nil))
    (dolist (item (if (tl-abn-node-p within 'Sequence)
                      (cdr within)
                    (list within)))
      (cond
       ((tl-abn-node-p item 'Nothing) nil)
       ((or (tl-abn-node-p item 'Id)
            (tl-abn-node-p item 'Apply)
            (and (tl-abn-node-p item 'If)
                 (tl-aldor-parse--cat-valued-p item)))
        (push item cats))
       (t (push item others))))
    (setq cats (nreverse cats)
          others (nreverse others))
    (let ((copied (append base-items cats)))
      (if copied
          (cons (apply #'tl-aldor-parse--node 'Apply
                       (tl-aldor-parse--named-id-nil 'Join) copied)
                (if others
                    (tl-aldor-parse--sequence-node others)
                  (tl-aldor-parse--node 'Nothing)))
        (cons base within)))))

(defun tl-aldor-parse--with-remove-dups (within)
  "Replace later equal elements of WITHIN with Nothing, as `abnWith'."
  (if (not (tl-abn-node-p within 'Sequence))
      within
    (let* ((items (copy-sequence (cdr within)))
           (n (length items)))
      (dotimes (i n)
        (let ((a (nth i items)))
          (unless (tl-abn-node-p a 'Nothing)
            (cl-loop for j from (1+ i) below n
                     for b = (nth j items)
                     unless (tl-abn-node-p b 'Nothing)
                     when (tl-aldor-parse--abn-equal a b)
                     do (setf (nth j items)
                              (tl-aldor-parse--node 'Nothing))))))
      (tl-aldor-parse--sequence-node items))))

(defun tl-aldor-parse--default-node (defs)
  "Return a Default node for the declarations in DEFS."
  (if (and (= (length defs) 1)
           (tl-abn-node-p (car defs) 'Default))
      (car defs)
    (tl-aldor-parse--node
     'Default
     (if (= (length defs) 1)
         (car defs)
       (tl-aldor-parse--sequence-node defs)))))

(defun tl-aldor-parse--with-merge-defaults (within)
  "Normalise WITHIN to Nothing, one node or a sequence."
  (if (not (tl-abn-node-p within 'Sequence))
      within
    (let ((normals nil) (defs nil))
      (dolist (item (cdr within))
        (if (tl-abn-node-p item 'Default)
            (let ((body (nth 1 item)))
              (cond
               ((tl-abn-node-p body 'Sequence)
                (dolist (one (cdr body))
                  (push one defs)))
               ((tl-abn-node-p body 'Declare)
                (push item defs))
               (t (push body defs))))
          (push item normals)))
      (setq normals (nreverse normals)
            defs (nreverse defs))
      (let ((normc (length normals))
            (defc (length defs)))
        (cond
         ((= normc 0)
          (if (= defc 0)
              within
            (tl-aldor-parse--default-node defs)))
         ((= defc 0)
          (if (= normc 1)
              (car normals)
            (tl-aldor-parse--sequence-node normals)))
         (t
          (tl-aldor-parse--sequence-node
           (append normals (list (tl-aldor-parse--default-node defs))))))))))

(defun tl-aldor-parse--normalise-with (base within)
  "Return the `abnWith' normal form of BASE and WITHIN."
  (setq base (tl-aldor-parse--with-flatten base)
        within (tl-aldor-parse--with-flatten within))
  (while (and (tl-abn-node-p within 'With)
              (tl-abn-node-p (nth 1 within) 'Nothing))
    (setq within (nth 2 within)))
  (while (and (tl-abn-node-p base 'With)
              (tl-abn-node-p (nth 1 base) 'Nothing))
    (setq within (tl-aldor-parse--sequence-node
                  (append (tl-aldor-parse--sequence-items (nth 2 base))
                          (tl-aldor-parse--sequence-items within)))
          base (nth 1 base)))
  (when (tl-abn-node-p base 'Sequence)
    (setq within (tl-aldor-parse--sequence-node
                  (append (cdr base)
                          (tl-aldor-parse--sequence-items within)))
          base (tl-aldor-parse--node 'Nothing)))
  ;; The reference normalises the whole tree once before and once after
  ;; macro expansion.  The first pass blanks duplicate with-body items to
  ;; Nothing; the second pass then rebuilds a base-join body without them.
  (setq within (tl-aldor-parse--with-remove-dups within))
  (let ((parts (tl-aldor-parse--with-category-base base within)))
    (setq base (car parts)
          within (cdr parts)))
  (when (tl-aldor-parse--join-p base)
    (setq base (tl-aldor-parse--join-normalise base)))
  (setq within (tl-aldor-parse--with-remove-dups within))
  (setq within (tl-aldor-parse--with-merge-defaults within))
  (tl-aldor-parse--node 'With base within))

(defun tl-aldor-parse--normalise-export (what from to)
  "Return the `abnExport' normal form of WHAT FROM TO.
An export to Foreign becomes ForeignExport, and a comma-separated
origin becomes a Sequence of exports."
  (let ((to-name (tl-aldor-parse--origin-name to)))
    (cond
     ((or (eq to-name 'Foreign)
          (and (tl-abn-node-p to 'Apply)
               (eq (tl-aldor-parse--id-name (nth 1 to)) 'Foreign)))
      (tl-aldor-parse--node 'ForeignExport what to))
     ((tl-abn-node-p to 'Nothing)
      (let ((origins (tl-aldor-parse--split-origin from)))
        (if (cdr origins)
            (apply #'tl-aldor-parse--node 'Sequence
                   (mapcar (lambda (one)
                             (tl-aldor-parse--node
                              'Export what one (tl-aldor-parse--node 'Nothing)))
                           origins))
          (tl-aldor-parse--node 'Export what from to))))
     (t (tl-aldor-parse--node 'Export what from to)))))

(defun tl-aldor-parse--macro-params (params)
  "Return PARAMS as the Comma of Ids an MLambda carries.
A parameter Declare loses its type, as `abnMLambda' does."
  (let ((items (cond ((tl-abn-node-p params 'Comma) (cdr params))
                     ((or (tl-abn-node-p params 'Id)
                          (tl-abn-node-p params 'Declare))
                      (list params))
                     ((consp params) params)
                     (t nil))))
    (apply #'tl-aldor-parse--node
           'Comma
           (mapcar (lambda (param)
                     (cond
                      ((tl-abn-node-p param 'Declare) (nth 1 param))
                      ((tl-abn-node-p param 'Id) param)
                      (t param)))
                   items))))

(defun tl-aldor-parse--macro-lambda (node)
  "Return Lambda NODE as the MLambda shape `abnMLambda' builds."
  (if (tl-abn-node-p node 'Lambda)
      (let ((params (tl-aldor-parse--macro-params (nth 1 node)))
            (body (nth 3 node)))
        (tl-aldor-parse--node
         'MLambda params
         (if (tl-abn-node-p body 'Lambda)
             (tl-aldor-parse--macro-lambda body)
           body)))
    node))

(defun tl-aldor-parse--macro-define (node)
  "Return Define NODE as the MDefine/MLambda pair `abnMDefine' builds."
  (let* ((lhs (nth 1 node))
         (target (if (tl-abn-node-p lhs 'Declare) (nth 1 lhs) lhs))
         (rhs (nth 2 node)))
    (tl-aldor-parse--node 'MDefine target
                          (if (tl-abn-node-p rhs 'Lambda)
                              (tl-aldor-parse--macro-lambda rhs)
                            rhs))))

(defun tl-aldor-parse--macro-node (expr)
  "Return the `abnMacro' normal form of macro body EXPR.
A block becomes a Sequence of Macro nodes, a definition becomes
MDefine, a lambda becomes MLambda, and a where keeps its context around
the normalised expression."
  (while (and (consp expr) (eq (car expr) 'Paren))
    (setq expr (nth 1 expr)))
  (cond
   ((tl-abn-node-p expr 'Lambda)
    (tl-aldor-parse--macro-lambda expr))
   ((tl-abn-node-p expr 'Define)
    (tl-aldor-parse--macro-define expr))
   ((tl-abn-node-p expr 'Sequence)
    (apply #'tl-aldor-parse--node 'Sequence
           (mapcar #'tl-aldor-parse--macro-node (cdr expr))))
   ((tl-abn-node-p expr 'Where)
    (tl-aldor-parse--node 'Where (nth 1 expr)
                          (tl-aldor-parse--macro-node (nth 2 expr))))
   (t (tl-aldor-parse--node 'Macro expr))))

(defun tl-aldor-parse--declaration (parser)
  "Parse a Declaration from PARSER."
  (let ((keyword (tl-aldor-parse--text parser)))
    (tl-aldor-parse--advance parser)
    (cond
     ((equal keyword "macro")
      (tl-aldor-parse--macro-node (tl-aldor-parse--macro-body parser)))
     ((equal keyword "extend")
      (tl-aldor-parse--node 'Extend (tl-aldor-parse--sig parser)))
     ((equal keyword "local")
      (tl-aldor-parse--node 'Local (tl-aldor-parse--sig parser)))
     ((equal keyword "free")
      (tl-aldor-parse--node 'Free (tl-aldor-parse--sig parser)))
     ((equal keyword "fluid")
      (tl-aldor-parse--node 'Fluid (tl-aldor-parse--sig parser)))
     ((equal keyword "default")
      (tl-aldor-parse--node 'Default (tl-aldor-parse--sig parser)))
     ((equal keyword "fix")
      (tl-aldor-parse--node 'Fix (tl-aldor-parse--sig parser)))
     ((equal keyword "define")
      ;; `define' is delta-equivalent to its body, so DDefine normalises
      ;; away.
      (tl-aldor-parse--sig parser))
     ((equal keyword "inline")
      (let ((what (tl-aldor-parse--optional-sig parser))
            (from (tl-aldor-parse--optional-from parser)))
        (tl-aldor-parse--node 'Inline
                              (tl-aldor-parse--declaration-with what)
                              from)))
     ((equal keyword "import")
      (let ((what (tl-aldor-parse--optional-sig parser))
            (from (tl-aldor-parse--optional-from parser)))
        (tl-aldor-parse--node 'Import
                              (tl-aldor-parse--declaration-with what)
                              from)))
     ((equal keyword "export")
      (let* ((what (tl-aldor-parse--optional-sig parser))
             (to (if (tl-aldor-parse--at-kw-p parser "to")
                     (progn
                       (tl-aldor-parse--advance parser)
                       (tl-aldor-parse--infixed parser))
                   (tl-aldor-parse--node 'Nothing)))
             (from (tl-aldor-parse--optional-from parser))
             ;; `abnExport' leaves `export WHAT;' alone, and an export
             ;; to a destination keeps WHAT unwrapped; only an export
             ;; from a source wraps the body in a base-less With.
             (what (if (and (tl-abn-node-p to 'Nothing)
                            (not (tl-abn-node-p from 'Nothing)))
                       (tl-aldor-parse--declaration-with what)
                     what)))
        (tl-aldor-parse--node 'Export what from to)))
     (t (tl-aldor-parse--error parser "unsupported declaration `%s'" keyword)))))

(defun tl-aldor-parse--macro-body (parser)
  "Parse the body of a `macro' declaration from PARSER."
  (cond
   ((tl-aldor-parse--at-kw-p parser "import")
    (tl-aldor-parse--declaration parser))
   ((tl-aldor-parse--at-kw-p parser "export")
    (tl-aldor-parse--declaration parser))
   (t (tl-aldor-parse--sig parser))))

;;; Bindings and statements

(defun tl-aldor-parse--binding (parser)
  "Parse a Binding from PARSER."
  (cond
   ((tl-aldor-parse--at-kw-p parser "if")
    (tl-aldor-parse--if-statement parser))
   ((tl-aldor-parse--member-kw-p parser tl-aldor-parse--iterator-keywords)
    (let ((iterators (tl-aldor-parse--iterators parser)))
      (tl-aldor-parse--expect-kw parser "repeat")
      (apply #'tl-aldor-parse--node 'Repeat
             (cons (tl-aldor-parse--binding parser) iterators))))
   ((tl-aldor-parse--member-kw-p parser tl-aldor-parse--flow-keywords)
    (tl-aldor-parse--flow parser))
   (t (tl-aldor-parse--simple-binding parser))))

(defun tl-aldor-parse--binding-suffix (parser lhs)
  "Parse the operator and body that may follow the binding head LHS.
PARSER is positioned just after LHS."
  (cond
     ((tl-aldor-parse--member-kw-p parser tl-aldor-parse--iterator-keywords)
      (let* ((iterators (tl-aldor-parse--iterators parser))
             (collect (apply #'tl-aldor-parse--node 'Collect
                             (cons lhs iterators))))
        (if (tl-aldor-parse--at-kw-p parser "repeat")
            (progn
              (tl-aldor-parse--advance parser)
              (apply #'tl-aldor-parse--node 'Repeat
                     (cons (tl-aldor-parse--binding parser) iterators)))
          (if (tl-aldor-parse--at-op-p parser "=>")
              (progn
                (tl-aldor-parse--advance parser)
                (tl-aldor-parse--node 'Exit (tl-aldor-parse--test collect)
                                      (tl-aldor-parse--binding parser)))
            collect))))
     ((tl-aldor-parse--at-op-p parser "=>")
      (tl-aldor-parse--advance parser)
      (tl-aldor-parse--node 'Exit (tl-aldor-parse--test lhs)
                            (tl-aldor-parse--binding parser)))
     ((tl-aldor-parse--at-op-p parser ":=")
      (tl-aldor-parse--advance parser)
      (tl-aldor-parse--node 'Assign lhs (tl-aldor-parse--binding parser)))
     ((tl-aldor-parse--at-op-p parser "==")
      (tl-aldor-parse--advance parser)
      (tl-aldor-parse--define lhs (tl-aldor-parse--binding parser)))
     ((tl-aldor-parse--at-op-p parser "==>")
      (tl-aldor-parse--advance parser)
      (tl-aldor-parse--node 'MDefine lhs (tl-aldor-parse--binding parser)))
     ((tl-aldor-parse--at-op-p parser "+->")
      (tl-aldor-parse--advance parser)
      (tl-aldor-parse--lambda lhs (tl-aldor-parse--binding parser) nil))
     ((tl-aldor-parse--at-op-p parser "+->*")
      (tl-aldor-parse--advance parser)
      (tl-aldor-parse--lambda lhs (tl-aldor-parse--binding parser) t))
     (t lhs)))

(defun tl-aldor-parse--simple-binding (parser)
  "Parse a binding that starts with an Infixed expression from PARSER."
  (tl-aldor-parse--binding-suffix parser (tl-aldor-parse--infixed parser)))

(defun tl-aldor-parse--if-statement (parser)
  "Parse an `if' statement from PARSER."
  (tl-aldor-parse--expect-kw parser "if")
  (let ((condition (tl-aldor-parse--comma-item parser)))
    (tl-aldor-parse--expect-kw parser "then")
    (let ((then-part (tl-aldor-parse--binding parser))
          (else-part (tl-aldor-parse--node 'Nothing)))
      (when (tl-aldor-parse--at-kw-p parser "else")
        (tl-aldor-parse--advance parser)
        (setq else-part (tl-aldor-parse--binding parser)))
      (tl-aldor-parse--node 'If (tl-aldor-parse--test condition)
                            then-part else-part))))

(defun tl-aldor-parse--flow (parser)
  "Parse a flow statement from PARSER."
  (let ((keyword (tl-aldor-parse--text parser)))
    (tl-aldor-parse--advance parser)
    (cond
     ((equal keyword "repeat")
      (tl-aldor-parse--node 'Repeat (tl-aldor-parse--binding parser)))
     ((equal keyword "try")
      (tl-aldor-parse--try-statement parser))
     ((equal keyword "select")
      (let ((subject (tl-aldor-parse--binding parser)))
        (tl-aldor-parse--expect-kw parser "in")
        (tl-aldor-parse--node 'Select subject
                              (tl-aldor-parse--binding parser))))
     ((equal keyword "do")
      (tl-aldor-parse--node 'Do (tl-aldor-parse--binding parser)))
     ((equal keyword "delay")
      (tl-aldor-parse--node 'Delay (tl-aldor-parse--binding parser)))
     ((equal keyword "ref")
      (tl-aldor-parse--node 'Reference (tl-aldor-parse--binding parser)))
     ((member keyword '("generate" "xgenerate"))
      (let ((bound (if (tl-aldor-parse--at-kw-p parser "to")
                       (progn
                         (tl-aldor-parse--advance parser)
                         (let ((bound (tl-aldor-parse--comma-item parser)))
                           (tl-aldor-parse--expect-kw parser "of")
                           bound))
                     (tl-aldor-parse--node 'Nothing)))
            (body (tl-aldor-parse--binding parser)))
        (tl-aldor-parse--node
         (if (equal keyword "generate") 'Generate 'XGenerate)
         bound body)))
     ((equal keyword "assert")
      (tl-aldor-parse--node 'Assert
                            (tl-aldor-parse--test (tl-aldor-parse--binding parser))))
     ((member keyword '("iterate" "break"))
      (let ((name (if (tl-aldor-parse--starts-expression-p parser)
                      (tl-aldor-parse--name parser)
                    (tl-aldor-parse--node 'Nothing))))
        (tl-aldor-parse--node (if (equal keyword "iterate") 'Iterate 'Break)
                              name)))
     ((equal keyword "return")
      (let ((value (if (or (tl-aldor-parse--at-op-p parser ";")
                           (tl-aldor-parse--at-op-p parser "}")
                           (tl-aldor-parse--at-op-p parser ")")
                           (tl-aldor-parse--eof-p parser))
                       (tl-aldor-parse--node 'Nothing)
                     (tl-aldor-parse--binding parser))))
        (tl-aldor-parse--node 'Return value)))
     ((equal keyword "yield")
      (tl-aldor-parse--node 'Yield (tl-aldor-parse--binding parser)))
     ((member keyword '("throw" "except"))
      (tl-aldor-parse--node 'Raise (tl-aldor-parse--binding parser)))
     ((equal keyword "goto")
      (tl-aldor-parse--node 'Goto (tl-aldor-parse--name parser)))
     ((equal keyword "never")
      (tl-aldor-parse--node 'Never))
     (t (tl-aldor-parse--error parser "unsupported flow statement `%s'"
                               keyword)))))

(defun tl-aldor-parse--try-statement (parser)
  "Parse the parts of a `try' statement following the keyword from PARSER."
  (let ((body (tl-aldor-parse--binding parser))
        (id (tl-aldor-parse--node 'Nothing))
        (cases (tl-aldor-parse--node 'Nothing))
        (always (tl-aldor-parse--node 'Nothing)))
    (cond
     ((tl-aldor-parse--at-kw-p parser "catch")
      (tl-aldor-parse--advance parser))
     ((tl-aldor-parse--at-kw-p parser "but")
      (tl-aldor-parse--advance parser))
     (t (tl-aldor-parse--error parser "expected `catch'")))
    (setq id (tl-aldor-parse--binding parser))
    (tl-aldor-parse--expect-kw parser "in")
    (setq cases (tl-aldor-parse--binding parser))
    (when (memq (and (eq (tl-aldor-parse--kind parser) 'kw)
                     (intern (tl-aldor-parse--text parser)))
                '(finally always))
      (tl-aldor-parse--advance parser)
      (setq always (tl-aldor-parse--binding parser)))
    (tl-aldor-parse--node 'Try body id cases always)))

(defun tl-aldor-parse--iterators (parser)
  "Parse one or more iterators from PARSER and return them as a list."
  (let ((iterators nil))
    (while (tl-aldor-parse--member-kw-p parser tl-aldor-parse--iterator-keywords)
      (push (tl-aldor-parse--iterator parser) iterators))
    (nreverse iterators)))

(defun tl-aldor-parse--iterator (parser)
  "Parse one iterator from PARSER."
  (let ((keyword (tl-aldor-parse--text parser)))
    (tl-aldor-parse--advance parser)
    (cond
     ((equal keyword "while")
      (tl-aldor-parse--node 'While
                            (tl-aldor-parse--test (tl-aldor-parse--infixed parser))))
     ((member keyword '("for" "xfor"))
      (let* ((lhs (cond
                   ((tl-aldor-parse--at-kw-p parser "free")
                    (tl-aldor-parse--advance parser)
                    (tl-aldor-parse--node 'Free (tl-aldor-parse--infixed parser)))
                   ((tl-aldor-parse--at-kw-p parser "local")
                    (tl-aldor-parse--advance parser)
                    (tl-aldor-parse--node 'Local (tl-aldor-parse--infixed parser)))
                   ((tl-aldor-parse--at-kw-p parser "fluid")
                    (tl-aldor-parse--advance parser)
                    (tl-aldor-parse--node 'Fluid (tl-aldor-parse--infixed parser)))
                   (t (tl-aldor-parse--infixed parser))))
             (in (progn
                   (tl-aldor-parse--expect-kw parser "in")
                   (tl-aldor-parse--infixed parser)))
             (suchthat (if (tl-aldor-parse--at-op-p parser "|")
                           (progn
                             (tl-aldor-parse--advance parser)
                             (tl-aldor-parse--test
                              (tl-aldor-parse--infixed parser)))
                         (tl-aldor-parse--node 'Nothing))))
        (tl-aldor-parse--node (if (equal keyword "for") 'For 'XFor)
                              lhs in suchthat)))
     (t (tl-aldor-parse--error parser "unsupported iterator `%s'" keyword)))))

;;; Definition and lambda normalisation

(defun tl-aldor-parse--dom-valued-p (node)
  "Return non-nil when NODE is a domain-valued body.
This mirrors `abnIsDomValued' in the reference compiler."
  (cond
   ((not (consp node)) nil)
   ((tl-abn-node-p node 'Add) t)
   ((tl-abn-node-p node 'Exit) (tl-aldor-parse--dom-valued-p (nth 2 node)))
   ((tl-abn-node-p node 'Return) (tl-aldor-parse--dom-valued-p (nth 1 node)))
   ((tl-abn-node-p node 'Where) (tl-aldor-parse--dom-valued-p (nth 2 node)))
   ((tl-abn-node-p node 'If)
    (or (tl-aldor-parse--dom-valued-p (nth 2 node))
        (tl-aldor-parse--dom-valued-p (nth 3 node))))
   ((tl-abn-node-p node 'Sequence)
    (let ((args (cdr node)))
      (cond ((null args) nil)
            ((null (cdr args)) (tl-aldor-parse--dom-valued-p (car args)))
            ((tl-aldor-parse--dom-valued-p (car (last args))) t)
            (t (cl-some (lambda (arg)
                          (and (or (tl-abn-node-p arg 'Return)
                                   (tl-abn-node-p arg 'Exit))
                               (tl-aldor-parse--dom-valued-p arg)))
                        (butlast args))))))
   (t nil)))

(defun tl-aldor-parse--declare-args (apply-node)
  "Return the declared argument Comma of APPLY-NODE.
Bare Id arguments gain an empty Declare, as `abNewApplyDeclaredArg'
does."
  (let ((args (cdr (cdr apply-node))))
    (when (and (= (length args) 1) (tl-abn-node-p (car args) 'Comma))
      (setq args (cdr (car args))))
    (apply #'tl-aldor-parse--node
           'Comma
           (mapcar (lambda (arg)
                     (if (tl-abn-node-p arg 'Id)
                         (tl-aldor-parse--node
                          'Declare arg (tl-aldor-parse--node 'Nothing))
                       arg))
                   args))))

(defun tl-aldor-parse--lambda-type (args rtype)
  "Return the arrow type for ARGS and RTYPE.
ARGS is the declared argument Comma."
  (if (tl-abn-node-p rtype 'Nothing)
      (tl-aldor-parse--node 'Nothing)
    (let* ((children (cdr args))
           (formal (cl-every (lambda (arg)
                               (or (tl-abn-node-p arg 'Declare)
                                   (tl-abn-node-p arg 'Define)))
                             children))
           (arg-type (cond
                      ((and (= (length children) 1) formal) (car children))
                      ((and formal (or (null children) (> (length children) 1)))
                       args)
                      (t (tl-aldor-parse--node 'Nothing)))))
      (if (tl-abn-node-p arg-type 'Nothing)
          (tl-aldor-parse--node 'Nothing)
        (tl-aldor-parse--apply (tl-aldor-parse--named-id-nil '->)
                               (list arg-type rtype))))))

(defun tl-aldor-parse--named-id-nil (name)
  "Return an Id node named NAME without a source position."
  (tl-abn-id name))

(defun tl-aldor-parse--define (lhs rhs)
  "Return the normalised Define node of LHS and RHS."
  (let* ((type (and (tl-abn-node-p lhs 'Declare) (nth 2 lhs)))
         (target (and type (nth 1 lhs)))
         (base (if type target lhs)))
    (when (and type
               (tl-aldor-parse--dom-valued-p rhs)
               (or (tl-abn-node-p type 'Apply)
                   (and (tl-abn-node-p type 'Id)
                        (not (eq (tl-aldor-parse--id-name type) 'Type)))))
      (setq type (tl-aldor-parse--node 'With type (tl-aldor-parse--node 'Nothing))))
    (when (and target (tl-abn-node-p base 'Apply))
      (setq rhs (tl-aldor-parse--node
                 'Label (tl-aldor-parse--define-target base) rhs)))
    (setq lhs base)
    (while (tl-abn-node-p lhs 'Apply)
      (let ((args (tl-aldor-parse--declare-args lhs)))
        (setq rhs (tl-aldor-parse--node 'Lambda args type rhs))
        (setq type (tl-aldor-parse--lambda-type args type))
        (setq lhs (nth 1 lhs))))
    (when (and type (not (tl-abn-node-p type 'Nothing)))
      (setq lhs (tl-aldor-parse--node 'Declare lhs type)))
    (tl-aldor-parse--node 'Define lhs rhs)))

(defun tl-aldor-parse--define-target (apply-node)
  "Return the leftmost Id of APPLY-NODE, or Nothing."
  (let ((node apply-node))
    (while (tl-abn-node-p node 'Apply)
      (setq node (nth 1 node)))
    (if (tl-abn-node-p node 'Id)
        node
      (tl-aldor-parse--node 'Nothing))))

(defun tl-aldor-parse--id-name (id)
  "Return the name symbol of Id node ID."
  (tl-abn-id-name id))

(defun tl-aldor-parse--lambda (lhs rhs packed)
  "Return the normalised Lambda node of LHS and RHS.
When PACKED is non-nil the lambda is a packed `+->*' lambda."
  (let ((type (tl-aldor-parse--node 'Nothing)))
    (when (tl-abn-node-p lhs 'Declare)
      (setq type (nth 2 lhs)
            lhs (nth 1 lhs)))
    (while (tl-abn-node-p lhs 'Apply)
      (let ((args (tl-aldor-parse--declare-args lhs)))
        (setq rhs (tl-aldor-parse--node (if packed 'PLambda 'Lambda)
                                        args type rhs))
        (setq type (tl-aldor-parse--lambda-type args type))
        (setq lhs (nth 1 lhs))))
    (unless (tl-abn-node-p lhs 'Comma)
      (setq lhs (tl-aldor-parse--node 'Comma lhs)))
    (tl-aldor-parse--node (if packed 'PLambda 'Lambda) lhs type rhs)))

;;; Infixed expressions and declarations

(defun tl-aldor-parse--op-qual-tail (parser)
  "Parse an OpQualTail from PARSER."
  (let ((node (tl-aldor-parse--molecule parser)))
    (if (tl-aldor-parse--at-op-p parser "$")
        (progn
          (tl-aldor-parse--advance parser)
          (tl-aldor-parse--node 'Qualify node
                                (tl-aldor-parse--op-qual-tail parser)))
      node)))

(defun tl-aldor-parse--operator (parser)
  "Consume an operator name from PARSER, including a `$' qualification."
  (let ((op (tl-aldor-parse--name parser)))
    (if (tl-aldor-parse--at-op-p parser "$")
        (progn
          (tl-aldor-parse--advance parser)
          (tl-aldor-parse--node 'Qualify op
                                (tl-aldor-parse--op-qual-tail parser)))
      op)))

(defun tl-aldor-parse--infixed (parser)
  "Parse an Infixed expression from PARSER."
  (if (tl-aldor-parse--at-block-p parser)
      (tl-aldor-parse--block parser)
    (let ((node (tl-aldor-parse--infixed-expr parser)))
      (cond
       ((tl-aldor-parse--at-op-p parser ":")
        (tl-aldor-parse--advance parser)
        (tl-aldor-parse--node 'Declare node (tl-aldor-parse--type parser)))
       ((tl-aldor-parse--at-op-p parser ":*")
        (tl-aldor-parse--advance parser)
        (tl-aldor-parse--node 'Hide node (tl-aldor-parse--type parser)))
       (t node)))))

(defun tl-aldor-parse--infixed-expr (parser)
  "Parse an InfixedExpr from PARSER."
  (if (and (tl-aldor-parse--operator-name-p parser)
           (not (and (or (tl-aldor-parse--member-op-p
                          parser tl-aldor-parse--plus-ops)
                         (tl-aldor-parse--relation-p parser))
                     (tl-aldor-parse--prefix-operand-p parser))))
      (tl-aldor-parse--coercion-suffix
       parser (tl-aldor-parse--operator parser))
    (tl-aldor-parse--e3 parser)))

(defun tl-aldor-parse--coercion-suffix (parser node)
  "Apply the coercion suffix of NODE read from PARSER."
  (let ((done nil))
    (while (not done)
      (cond
       ((tl-aldor-parse--at-op-p parser "::")
        (tl-aldor-parse--advance parser)
        (setq node (tl-aldor-parse--node 'CoerceTo node
                                        (tl-aldor-parse--e12 parser))))
       ((tl-aldor-parse--at-op-p parser "@")
        (tl-aldor-parse--advance parser)
        (setq node (tl-aldor-parse--node 'RestrictTo node
                                        (tl-aldor-parse--e12 parser))))
       ((tl-aldor-parse--at-kw-p parser "pretend")
        (tl-aldor-parse--advance parser)
        (setq node (tl-aldor-parse--node 'PretendTo node
                                        (tl-aldor-parse--e12 parser))))
       (t (setq done t))))
    node))

(defun tl-aldor-parse--type (parser)
  "Parse a Type from PARSER."
  (tl-aldor-parse--e11-e12 parser))

;;; Expression layers

(defun tl-aldor-parse--e3 (parser)
  "Parse an E3 expression from PARSER."
  (let ((lhs (tl-aldor-parse--e4 parser)))
    (let ((done nil))
      (while (not done)
        (cond
         ((tl-aldor-parse--at-kw-p parser "and")
          (tl-aldor-parse--advance parser)
          (setq lhs (tl-aldor-parse--node
                     'And (tl-aldor-parse--test lhs)
                     (tl-aldor-parse--test (tl-aldor-parse--e4 parser)))))
         ((tl-aldor-parse--at-kw-p parser "or")
          (tl-aldor-parse--advance parser)
          (setq lhs (tl-aldor-parse--node
                     'Or (tl-aldor-parse--test lhs)
                     (tl-aldor-parse--test (tl-aldor-parse--e4 parser)))))
         ((tl-aldor-parse--member-op-p parser tl-aldor-parse--lattice-ops)
          (let ((op (tl-aldor-parse--operator parser)))
            (setq lhs (tl-aldor-parse--apply op
                                             (list lhs (tl-aldor-parse--e4 parser))))))
         (t (setq done t))))
      lhs)))

(defun tl-aldor-parse--e4 (parser)
  "Parse an E4 expression from PARSER."
  (let ((lhs (if (tl-aldor-parse--relation-p parser)
                 (let ((op (tl-aldor-parse--operator parser)))
                   (tl-aldor-parse--apply op (list (tl-aldor-parse--e5 parser))))
               (tl-aldor-parse--e5 parser))))
    (let ((done nil))
      (while (not done)
        (cond
         ((tl-aldor-parse--at-kw-p parser "has")
          (tl-aldor-parse--advance parser)
          (setq lhs (tl-aldor-parse--node 'Has lhs (tl-aldor-parse--e5 parser))))
         ((tl-aldor-parse--relation-p parser)
          (let ((op (tl-aldor-parse--operator parser)))
            (setq lhs (tl-aldor-parse--apply op
                                             (list lhs (tl-aldor-parse--e5 parser))))))
         (t (setq done t))))
      lhs)))

(defun tl-aldor-parse--e5 (parser)
  "Parse an E5 expression from PARSER."
  (let ((lhs (tl-aldor-parse--e6 parser)))
    (let ((done nil))
      (while (not done)
        (if (or (tl-aldor-parse--at-op-p parser "..")
                (tl-aldor-parse--at-kw-p parser "by"))
            (let ((op (tl-aldor-parse--operator parser)))
              (if (or (tl-aldor-parse--starts-expression-p parser)
                      (tl-aldor-parse--member-op-p parser
                                                   tl-aldor-parse--plus-ops))
                  (setq lhs (tl-aldor-parse--apply
                             op (list lhs (tl-aldor-parse--e6 parser))))
                (setq lhs (tl-aldor-parse--apply op (list lhs)))))
          (setq done t)))
      lhs)))

(defun tl-aldor-parse--e6 (parser)
  "Parse an E6 expression from PARSER."
  (let ((lhs (if (tl-aldor-parse--member-op-p parser tl-aldor-parse--plus-ops)
                 (let ((op (tl-aldor-parse--operator parser)))
                   (tl-aldor-parse--apply op (list (tl-aldor-parse--e7 parser))))
               (tl-aldor-parse--e7 parser))))
    (let ((done nil))
      (while (not done)
        (if (tl-aldor-parse--member-op-p parser tl-aldor-parse--plus-ops)
            (let ((op (tl-aldor-parse--operator parser)))
              (setq lhs (tl-aldor-parse--apply
                         op (list lhs (tl-aldor-parse--e7 parser)))))
          (setq done t)))
      lhs)))

(defun tl-aldor-parse--e7 (parser)
  "Parse an E7 expression from PARSER."
  (let ((lhs (tl-aldor-parse--e8 parser)))
    (while (tl-aldor-parse--member-kw-p parser tl-aldor-parse--quotient-ops)
      (let ((op (tl-aldor-parse--operator parser)))
        (setq lhs (tl-aldor-parse--apply op
                                         (list lhs (tl-aldor-parse--e8 parser))))))
    lhs))

(defun tl-aldor-parse--e8 (parser)
  "Parse an E8 expression from PARSER."
  (let ((lhs (tl-aldor-parse--e9 parser)))
    (while (tl-aldor-parse--member-op-p parser tl-aldor-parse--times-ops)
      (let ((op (tl-aldor-parse--operator parser)))
        (setq lhs (tl-aldor-parse--apply op
                                         (list lhs (tl-aldor-parse--e9 parser))))))
    lhs))

(defun tl-aldor-parse--e9 (parser)
  "Parse an E9 expression from PARSER."
  (let ((lhs (tl-aldor-parse--e11-e12 parser)))
    (if (tl-aldor-parse--member-op-p parser tl-aldor-parse--power-ops)
        (let ((op (tl-aldor-parse--operator parser)))
          (tl-aldor-parse--apply op (list lhs (tl-aldor-parse--e9 parser))))
      lhs)))

(defun tl-aldor-parse--e11-e12 (parser)
  "Parse an E11/E12 expression from PARSER."
  (let ((lhs (tl-aldor-parse--e12 parser)))
    (let ((done nil))
      (while (not done)
        (cond
         ((tl-aldor-parse--at-op-p parser "::")
          (tl-aldor-parse--advance parser)
          (setq lhs (tl-aldor-parse--node 'CoerceTo lhs
                                          (tl-aldor-parse--e12 parser))))
         ((tl-aldor-parse--at-op-p parser "@")
          (tl-aldor-parse--advance parser)
          (setq lhs (tl-aldor-parse--node 'RestrictTo lhs
                                          (tl-aldor-parse--e12 parser))))
         ((tl-aldor-parse--at-kw-p parser "pretend")
          (tl-aldor-parse--advance parser)
          (setq lhs (tl-aldor-parse--node 'PretendTo lhs
                                          (tl-aldor-parse--e12 parser))))
         (t (setq done t))))
      lhs)))

(defun tl-aldor-parse--e12 (parser)
  "Parse an E12 expression from PARSER."
  (let ((lhs (tl-aldor-parse--e13 parser)))
    (if (tl-aldor-parse--member-op-p parser tl-aldor-parse--arrow-ops)
        (let ((op (tl-aldor-parse--operator parser)))
          (tl-aldor-parse--apply op (list lhs (tl-aldor-parse--e12 parser))))
      lhs)))

(defun tl-aldor-parse--e13 (parser)
  "Parse an E13 expression from PARSER."
  (let ((lhs (tl-aldor-parse--e14 parser)))
    (if (tl-aldor-parse--at-op-p parser "$")
        (progn
          (tl-aldor-parse--advance parser)
          (tl-aldor-parse--node 'Qualify lhs (tl-aldor-parse--qual-tail parser)))
      lhs)))

(defun tl-aldor-parse--qual-tail (parser)
  "Parse a QualTail from PARSER."
  (let ((node (tl-aldor-parse--jleft parser)))
    (if (tl-aldor-parse--at-op-p parser "$")
        (progn
          (tl-aldor-parse--advance parser)
          (tl-aldor-parse--node 'Qualify node (tl-aldor-parse--qual-tail parser)))
      node)))

(defun tl-aldor-parse--e14 (parser)
  "Parse an E14 expression from PARSER."
  (let ((lhs (cond
              ((tl-aldor-parse--at-kw-p parser "with")
               (tl-aldor-parse--advance parser)
               (tl-aldor-parse--node 'With (tl-aldor-parse--node 'Nothing)
                                     (tl-aldor-parse--decl-molecule parser)))
              ((tl-aldor-parse--at-kw-p parser "add")
               (tl-aldor-parse--advance parser)
               (tl-aldor-parse--node 'Add (tl-aldor-parse--node 'Nothing)
                                     (tl-aldor-parse--decl-molecule parser)))
              (t (tl-aldor-parse--application parser)))))
    (let ((done nil))
      (while (not done)
        (cond
         ((tl-aldor-parse--at-kw-p parser "with")
          (tl-aldor-parse--advance parser)
          (setq lhs (tl-aldor-parse--node 'With lhs
                                          (tl-aldor-parse--decl-molecule parser))))
         ((tl-aldor-parse--at-kw-p parser "add")
          (tl-aldor-parse--advance parser)
          (setq lhs (tl-aldor-parse--node 'Add lhs
                                          (tl-aldor-parse--decl-molecule parser))))
         ((or (tl-aldor-parse--at-kw-p parser "except")
              (tl-aldor-parse--at-kw-p parser "throw"))
          (tl-aldor-parse--advance parser)
          (setq lhs (tl-aldor-parse--node 'Except lhs
                                          (tl-aldor-parse--e15 parser))))
         (t (setq done t))))
      lhs)))

(defun tl-aldor-parse--decl-molecule (parser)
  "Parse a DeclMolecule from PARSER."
  (cond
   ((tl-aldor-parse--at-block-p parser) (tl-aldor-parse--block parser))
   ((tl-aldor-parse--starts-expression-p parser) (tl-aldor-parse--application parser))
   (t (tl-aldor-parse--node 'Nothing))))

(defun tl-aldor-parse--e15 (parser)
  "Parse an E15 expression from PARSER."
  (tl-aldor-parse--application parser))

;;; Application and molecules

(defun tl-aldor-parse--application (parser)
  "Parse an Application from PARSER."
  (cond
   ((and (tl-aldor-parse--at-kw-p parser "not")
         (tl-aldor-parse--block-enclosure-start-p parser 1))
    (tl-aldor-parse--jleft parser))
   ((tl-aldor-parse--at-kw-p parser "not")
    (tl-aldor-parse--advance parser)
    (tl-aldor-parse--node 'Not
                          (tl-aldor-parse--test
                           (tl-aldor-parse--jright-atom parser))))
   (t
    (let ((lhs (tl-aldor-parse--jleft parser)))
      (if (tl-aldor-parse--starts-jright-atom-p parser)
          (tl-aldor-parse--apply lhs (list (tl-aldor-parse--jright-atom parser)))
        lhs)))))

(defun tl-aldor-parse--jleft (parser)
  "Parse a Jleft_Molecule_ from PARSER."
  (let ((node (if (tl-aldor-parse--at-kw-p parser "not")
                  (progn
                    (tl-aldor-parse--advance parser)
                    (tl-aldor-parse--node
                     'Not (tl-aldor-parse--test
                           (tl-aldor-parse--block-enclosure parser))))
                (tl-aldor-parse--molecule parser))))
    (let ((done nil))
      (while (not done)
        (cond
         ((tl-aldor-parse--block-enclosure-start-p parser)
          (setq node (tl-aldor-parse--apply
                      node (list (tl-aldor-parse--block-enclosure parser)))))
         ((tl-aldor-parse--at-op-p parser ".")
          (tl-aldor-parse--advance parser)
          (setq node (tl-aldor-parse--apply
                      node (list (tl-aldor-parse--block-molecule parser)))))
         (t (setq done t))))
      node)))

(defun tl-aldor-parse--jleft-atom (parser)
  "Parse a Jleft_Atom_ from PARSER."
  (let ((node (if (tl-aldor-parse--at-kw-p parser "not")
                  (progn
                    (tl-aldor-parse--advance parser)
                    (tl-aldor-parse--node
                     'Not (tl-aldor-parse--test
                           (tl-aldor-parse--block-enclosure parser))))
                (tl-aldor-parse--atom parser))))
    (let ((done nil))
      (while (not done)
        (cond
         ((tl-aldor-parse--block-enclosure-start-p parser)
          (setq node (tl-aldor-parse--apply
                      node (list (tl-aldor-parse--block-enclosure parser)))))
         ((tl-aldor-parse--at-op-p parser ".")
          (tl-aldor-parse--advance parser)
          (setq node (tl-aldor-parse--apply
                      node (list (tl-aldor-parse--block-molecule parser)))))
         (t (setq done t))))
      node)))

(defun tl-aldor-parse--jright-atom (parser)
  "Parse a Jright_Atom_ from PARSER."
  (if (tl-aldor-parse--at-kw-p parser "not")
      (progn
        (tl-aldor-parse--advance parser)
        (tl-aldor-parse--node 'Not
                              (tl-aldor-parse--test
                               (tl-aldor-parse--jright-atom parser))))
    (let ((node (tl-aldor-parse--jleft-atom parser)))
      (if (tl-aldor-parse--starts-jright-atom-p parser)
          (tl-aldor-parse--apply node (list (tl-aldor-parse--jright-atom parser)))
        node))))

(defun tl-aldor-parse--molecule (parser)
  "Parse a Molecule from PARSER."
  (cond
   ((tl-aldor-parse--enclosure-start-p parser)
    (tl-aldor-parse--enclosure parser))
   ((tl-aldor-parse--atom-start-p parser)
    (tl-aldor-parse--atom parser))
   (t (tl-aldor-parse--error parser "expected an expression, got `%s'"
                             (tl-aldor-parse--text parser)))))

(defun tl-aldor-parse--block-molecule (parser)
  "Parse a BlockMolecule from PARSER."
  (cond
   ((tl-aldor-parse--at-block-p parser) (tl-aldor-parse--block parser))
   (t (tl-aldor-parse--molecule parser))))

(defun tl-aldor-parse--block-enclosure (parser)
  "Parse a BlockEnclosure from PARSER."
  (if (tl-aldor-parse--at-block-p parser)
      (tl-aldor-parse--block parser)
    (tl-aldor-parse--enclosure parser)))

(defun tl-aldor-parse--atom (parser)
  "Parse an Atom from PARSER."
  (let ((token (tl-aldor-parse--token parser)))
    (pcase (tl-aldor-token-kind token)
      ('id (tl-aldor-parse--advance parser)
           (tl-aldor-parse--id-from-token token))
      ('int (tl-aldor-parse--advance parser)
            (tl-aldor-parse--node 'LitInteger (tl-aldor-token-text token)))
      ('float (tl-aldor-parse--advance parser)
              (tl-aldor-parse--node 'LitFloat (tl-aldor-token-text token)))
      ('string (tl-aldor-parse--advance parser)
               (tl-aldor-parse--node 'LitString (tl-aldor-token-text token)))
      ('op (if (member (tl-aldor-token-text token) '("#" "~"))
               (progn
                 (tl-aldor-parse--advance parser)
                 (tl-aldor-parse--id-from-token token))
             (tl-aldor-parse--error parser "expected an atom, got `%s'"
                                    (tl-aldor-token-text token))))
      (_ (tl-aldor-parse--error parser "expected an atom, got `%s'"
                                (tl-aldor-token-text token))))))

(defun tl-aldor-parse--enclosure (parser)
  "Parse an Enclosure from PARSER."
  (cond
   ((tl-aldor-parse--at-op-p parser "(") (tl-aldor-parse--paren parser))
   ((tl-aldor-parse--at-op-p parser "[") (tl-aldor-parse--bracket parser))
   ((tl-aldor-parse--at-op-p parser "'") (tl-aldor-parse--quoted-names parser))
   (t (tl-aldor-parse--error parser "expected an enclosure, got `%s'"
                             (tl-aldor-parse--text parser)))))

(defun tl-aldor-parse--paren (parser)
  "Parse a parenthesised expression from PARSER."
  (tl-aldor-parse--expect-op parser "(")
  (if (tl-aldor-parse--at-op-p parser ")")
      (progn
        (tl-aldor-parse--advance parser)
        (tl-aldor-parse--node 'Comma))
    (let ((node (tl-aldor-parse--labeled-sequence parser ")" nil)))
      (tl-aldor-parse--expect-op parser ")")
      node)))

(defun tl-aldor-parse--bracket (parser)
  "Parse a bracketed expression from PARSER."
  (tl-aldor-parse--expect-op parser "[")
  (if (tl-aldor-parse--at-op-p parser "]")
      (progn
        (tl-aldor-parse--advance parser)
        (tl-aldor-parse--apply (tl-aldor-parse--named-id-nil 'bracket)
                               (list (tl-aldor-parse--node 'Comma))))
    (let ((inside (tl-aldor-parse--labeled-sequence parser "]" nil)))
      (tl-aldor-parse--expect-op parser "]")
      (tl-aldor-parse--apply (tl-aldor-parse--named-id-nil 'bracket)
                             (list inside)))))

(defun tl-aldor-parse--quoted-names (parser)
  "Parse a quoted name list such as `'a, b' from PARSER."
  (tl-aldor-parse--expect-op parser "'")
  (if (tl-aldor-parse--at-op-p parser "'")
      (progn
        (tl-aldor-parse--advance parser)
        (tl-aldor-parse--apply (tl-aldor-parse--named-id-nil 'Enumeration)
                               (list (tl-aldor-parse--node 'Comma))))
    (let ((names (list (tl-aldor-parse--name parser))))
      (while (tl-aldor-parse--at-op-p parser ",")
        (tl-aldor-parse--advance parser)
        (push (tl-aldor-parse--name parser) names))
      (tl-aldor-parse--expect-op parser "'")
      (let ((type (tl-aldor-parse--named-id-nil 'Type)))
        (tl-aldor-parse--apply
         (tl-aldor-parse--named-id-nil 'Enumeration)
         (list (apply #'tl-aldor-parse--node 'Comma
                      (mapcar (lambda (name)
                                (tl-aldor-parse--node 'Declare name type))
                              (nreverse names)))))))))

;;; Blocks

(defun tl-aldor-parse--pile-item (parser)
  "Parse one semicolon-separated expression of a pile from PARSER.
The item ends at a `#backset', a `#backtab' or the end of input."
  (let ((items nil)
        (done nil))
    (while (not done)
      (cond
       ((or (tl-aldor-parse--at-sys-p parser "#backset")
            (tl-aldor-parse--at-sys-p parser "#backtab")
            (tl-aldor-parse--eof-p parser))
        (setq done t))
       (t
        (let* ((pre (tl-aldor-parse--doc-list parser 'predoc))
               (item (tl-aldor-parse--labeled parser))
               (post (tl-aldor-parse--doc-list parser 'postdoc))
               (item (tl-aldor-parse--document item pre))
               (item (tl-aldor-parse--document item post))
               (semicolon (tl-aldor-parse--at-op-p parser ";")))
          (when semicolon
            (tl-aldor-parse--advance parser)
            (setq item (tl-aldor-parse--document
                        item (tl-aldor-parse--doc-list parser 'postdoc))))
          (push item items)
          (unless semicolon (setq done t))))))
    (setq items (nreverse items))
    (cond ((null items) (tl-aldor-parse--node 'Nothing))
          ((null (cdr items)) (car items))
          (t (apply #'tl-aldor-parse--node 'Sequence items)))))

(defun tl-aldor-parse--pile-block (parser)
  "Parse a `#settab' ... `#backtab' block from PARSER."
  (tl-aldor-parse--expect-sys parser "#settab")
  (let ((items nil)
        (done nil))
    (while (not done)
      (cond
       ((tl-aldor-parse--at-sys-p parser "#backtab") (setq done t))
       ((tl-aldor-parse--eof-p parser)
        (tl-aldor-parse--error parser "unterminated pile"))
       (t
        (push (tl-aldor-parse--pile-item parser) items)
        (cond
         ((tl-aldor-parse--at-sys-p parser "#backset")
          (tl-aldor-parse--advance parser))
         ((tl-aldor-parse--at-sys-p parser "#backtab"))
         (t
          (tl-aldor-parse--error
           parser "expected `#backset' or `#backtab', got `%s'"
           (tl-aldor-parse--text parser)))))))
    (tl-aldor-parse--expect-sys parser "#backtab")
    (setq items (nreverse items))
    (cond ((null items) (tl-aldor-parse--node 'Sequence))
          ((null (cdr items)) (car items))
          (t (apply #'tl-aldor-parse--node 'Sequence items)))))

(defun tl-aldor-parse--block (parser)
  "Parse a braced or piled block from PARSER."
  (cond
   ((tl-aldor-parse--at-op-p parser "{")
    (tl-aldor-parse--advance parser)
    (let ((node (tl-aldor-parse--labeled-sequence parser "}" t)))
      (tl-aldor-parse--expect-op parser "}")
      node))
   ((tl-aldor-parse--at-sys-p parser "#settab")
    (tl-aldor-parse--pile-block parser))
   (t
    (tl-aldor-parse--error parser "expected a block, got `%s'"
                           (tl-aldor-parse--text parser)))))

;;; Normalisation and the public entry points

(defconst tl-aldor-parse--followers
  '("and" "always" "but" "catch" "else" "finally" "from" "in" "of" "or"
    "pretend" "then" "to" "where" "," "$" ":=" ":" ":*" "::" "." "=="
    "==>" "+->" "+->*")
  "Tokens that cannot start a new statement.
They mirror the follower flag of the reference token table; a `;`
inserted after `}` is deleted when one of these follows it.")

(defconst tl-aldor-parse--closers '("]" "}" ")" "|]" "|}" "|)")
  "Closing tokens that cannot start a new statement.")

(defconst tl-aldor-parse--layout-markers
  '("#settab" "#backset" "#backtab")
  "Spellings of the pile layout markers.")

(defun tl-aldor-parse--op-token-p (token text)
  "Return non-nil when TOKEN is the operator TEXT."
  (and (eq (tl-aldor-token-kind token) 'op)
       (equal (tl-aldor-token-text token) text)))

(defun tl-aldor-parse--semicolon (like)
  "Return a synthetic semicolon token placed like LIKE."
  (tl-aldor-token--make :kind 'op :text ";"
                        :start (tl-aldor-token-end like)
                        :end (tl-aldor-token-end like)))

(defun tl-aldor-parse--follower-p (token)
  "Return non-nil when TOKEN is a keyword or operator that follows.
An escaped identifier such as `_or' spells a reserved word but is an
`id' token, so it may still begin a statement."
  (and (memq (tl-aldor-token-kind token) '(kw op))
       (member (tl-aldor-token-text token) tl-aldor-parse--followers)))

(defun tl-aldor-parse--non-starter-p (token)
  "Return non-nil when TOKEN cannot begin a statement."
  (or (tl-aldor-parse--follower-p token)
      (and (eq (tl-aldor-token-kind token) 'op)
           (member (tl-aldor-token-text token) tl-aldor-parse--closers))
      (memq (tl-aldor-token-kind token) '(eof))))

(defun tl-aldor-parse--prepare-tokens (tokens)
  "Apply the reference lineariser's semicolon fixups to TOKENS.
A `;' is inserted after every `}', then a `;' whose successor cannot
start a statement is removed."
  (let ((with-semicolons nil)
        (length (length tokens)))
    (dotimes (index length)
      (let ((token (aref tokens index)))
        (push token with-semicolons)
        (when (tl-aldor-parse--op-token-p token "}")
          (let ((next (and (< (1+ index) length) (aref tokens (1+ index)))))
            (unless (and next (tl-aldor-parse--op-token-p next ";"))
              (push (tl-aldor-parse--semicolon token) with-semicolons))))))
    (setq with-semicolons (nreverse with-semicolons))
    (let ((result nil)
          (rest with-semicolons))
      (while rest
        (let ((token (car rest)))
          (if (and (tl-aldor-parse--op-token-p token ";")
                   (tl-aldor-parse--non-starter-p (or (cadr rest) token)))
              (setq rest (cdr rest))
            (push token result)
            (setq rest (cdr rest)))))
      (vconcat (nreverse result)))))

(defun tl-aldor-parse--layout (tokens)
  "Return TOKENS after pile layout and semicolon fixups.
`#pile' sections become block markers; a stream without them keeps its
tokens and only gains the semicolons the reference lineariser inserts
after `}'."
  (tl-aldor-parse--prepare-tokens (tl-aldor-apply-layout tokens)))

(defun tl-aldor-parse--normalize (node)
  "Normalise NODE by wrapping Exit children in singleton sequences.
This mirrors the `abn0Parts' traversal of the reference compiler."
  (cond
   ((not (consp node)) node)
   ((eq (car node) 'Id) node)
   ;; `abnDocumented' erases the wrapper and keeps the document as
   ;; comment metadata, which `-Fap' does not print.  The DocText node
   ;; is still built during parsing, but the normalised tree has none.
   ((eq (car node) 'Documented)
    (tl-aldor-parse--normalize (nth 1 node)))
   ((eq (car node) 'Import)
    (let ((args (mapcar #'tl-aldor-parse--normalize (cdr node))))
      (tl-aldor-parse--normalise-import (nth 0 args) (nth 1 args))))
   ((eq (car node) 'Inline)
    (let ((args (mapcar #'tl-aldor-parse--normalize (cdr node))))
      (tl-aldor-parse--normalise-inline (nth 0 args) (nth 1 args))))
   ((eq (car node) 'Export)
    (let ((args (mapcar #'tl-aldor-parse--normalize (cdr node))))
      (tl-aldor-parse--normalise-export
       (nth 0 args) (nth 1 args) (nth 2 args))))
   ((eq (car node) 'With)
    (let ((args (mapcar #'tl-aldor-parse--normalize (cdr node))))
      (tl-aldor-parse--normalise-with (nth 0 args) (nth 1 args))))
   (t (let* ((tag (car node))
             (args (mapcar #'tl-aldor-parse--normalize (cdr node)))
             (args (if (eq tag 'Sequence)
                       args
                     (mapcar (lambda (arg)
                               (if (tl-abn-node-p arg 'Exit)
                                   (tl-aldor-parse--node 'Sequence arg)
                                 arg))
                             args)))
             (node (cons tag args)))
        ;; `abnQualify': [Qualify [Apply f [...]] T] becomes
        ;; [Apply [Qualify f T] [...]].
        (if (and (eq tag 'Qualify)
                 (tl-abn-node-p (nth 1 node) 'Apply))
            (let ((what (nth 1 node))
                  (origin (nth 2 node)))
              (apply #'tl-aldor-parse--node 'Apply
                     (cons (tl-aldor-parse--node 'Qualify (nth 1 what) origin)
                           (nthcdr 2 what))))
          node)))))

(defun tl-aldor-parse-string (string &optional file)
  "Parse STRING as an Aldor program, reporting errors against FILE.
Return the annotated ABN tree."
  (let* ((tokens (tl-aldor-parse--layout (tl-aldor-tokenize string file)))
         (parser (tl-aldor-parser--make :tokens tokens))
         (node (tl-aldor-parse--labeled-sequence parser nil t)))
    (unless (tl-aldor-parse--eof-p parser)
      (tl-aldor-parse--error parser "unexpected `%s' after the program"
                             (tl-aldor-parse--text parser)))
    (tl-aldor-parse--normalize node)))

(defun tl-aldor-parse-file (file &optional include-dirs asserts)
  "Parse the Aldor source in FILE and return the annotated ABN tree.
INCLUDE-DIRS and ASSERTS are passed to `tl-aldor-preprocess-file'."
  (let* ((tokens (tl-aldor-parse--layout
                  (tl-aldor-tokenize-file file include-dirs asserts)))
         (parser (tl-aldor-parser--make :tokens tokens))
         (node (tl-aldor-parse--labeled-sequence parser nil t)))
    (unless (tl-aldor-parse--eof-p parser)
      (tl-aldor-parse--error parser "unexpected `%s' after the program"
                             (tl-aldor-parse--text parser)))
    (tl-aldor-parse--normalize node)))

(defun tl-aldor-parse-sexpr (node)
  "Return NODE in the unannotated s-expression shape `aldor -Fap' writes.
Macros are expanded first, as `-Fap' prints the post-`macEx' tree.  Id
nodes become symbols, `Nothing' becomes nil, and the remaining nodes
keep their tag and arguments."
  (setq node (tl-aldor-macro-expand node))
  (cond
   ((tl-abn-node-p node 'Id) (tl-abn-id-name node))
   ((tl-abn-node-p node 'Nothing) nil)
   ((tl-abn-node-p node 'LitInteger)
    (list 'LitInteger (nth 1 node)))
   ((tl-abn-node-p node 'LitFloat)
    (list 'LitFloat (nth 1 node)))
   ((tl-abn-node-p node 'LitString)
    (list 'LitString (nth 1 node)))
   ((and (consp node) (eq (car node) 'Documented))
    (tl-aldor-parse-sexpr (nth 1 node)))
   ((consp node)
    (cons (car node) (mapcar #'tl-aldor-parse-sexpr (cdr node))))
   (t node)))

(provide 'termlisp-aldor-parse)
;;; termlisp-aldor-parse.el ends here
