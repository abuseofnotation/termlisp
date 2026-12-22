;;; aldor-scope-test.el --- tests for the written-declaration scope pass -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; The scope pass is the parser-only substitute for `-Fabn' syme
;; annotations.  These tests pin the accessor contract the lowering
;; reads (`tl-abn-id-syme', `tl-abn-syme-name', `tl-abn-syme-type') and
;; the alias and record cases the five B1 sites need.

;;; Code:

(require 'ert)
(require 'termlisp)
(require 'termlisp-aldor-parse)

(defun tl-aldor-scope-test--ids (node)
  "Return every Id in NODE."
  (cond
   ((not (consp node)) nil)
   ((eq (car node) 'Id) (list node))
   ((not (listp (cdr node))) nil)
   (t (mapcan #'tl-aldor-scope-test--ids (cdr node)))))

(defun tl-aldor-scope-test--id (tree name)
  "Return the first Id named NAME in TREE."
  (cl-find-if (lambda (id) (eq (tl-abn-id-name id) name))
              (tl-aldor-scope-test--ids tree)))

(defun tl-aldor-scope-test--tree (source)
  "Parse and annotate SOURCE."
  (tl-aldor-scope-annotate (tl-aldor-parse-string source "<t>")))

(defun tl-aldor-scope-test--find (node predicate)
  "Return the first node in NODE satisfying PREDICATE."
  (cond
   ((not (consp node)) nil)
   ((funcall predicate node) node)
   ((not (listp (cdr node))) nil)
   (t (cl-loop for child in (cdr node)
               thereis (tl-aldor-scope-test--find child predicate)))))

(defun tl-aldor-scope-test--nodes (node predicate)
  "Return every node in NODE satisfying PREDICATE, in walk order."
  (let (out)
    (cl-labels ((walk (n)
                  (when (consp n)
                    (when (funcall predicate n) (push n out))
                    (when (listp (cdr n))
                      (dolist (child (cdr n)) (walk child))))))
      (walk node))
    (nreverse out)))

(defun tl-aldor-scope-test--type-name (type)
  "Return TYPE reduced to symbol names for structural assertions."
  (cond
   ((null type) nil)
   ((tl-abn-node-p type 'Id) (tl-abn-id-name type))
   ((tl-abn-node-p type 'Apply)
    (cons (tl-aldor-scope-test--type-name (nth 1 type))
          (mapcar #'tl-aldor-scope-test--type-name (cddr type))))
   ((tl-abn-node-p type 'Declare)
    (list 'Declare
          (tl-aldor-scope-test--type-name (nth 1 type))
          (tl-aldor-scope-test--type-name (nth 2 type))))
   (t type)))

(ert-deftest tl-aldor-scope-infers-a-local-lambda-binding ()
  "A `+->' value gets its arrow type and its call gets the result."
  (let* ((tree (tl-aldor-scope-test--tree
                (concat "g(): Integer == {\n"
                        "  f := (x: Integer): Integer +-> x + 1;\n"
                        "  f 2\n"
                        "};")))
         (lambda (tl-aldor-scope-test--find
                  tree (lambda (n)
                         (and (tl-abn-node-p n 'Lambda)
                              (cdr (nth 1 n))))))
         (call (tl-aldor-scope-test--find
                tree (lambda (n)
                       (and (tl-abn-node-p n 'Apply)
                            (eq (tl-abn-id-name
                                 (nth 1 n)) 'f)))))
         (lambda-type (tl-aldor-scope--node-type lambda))
         (call-type (tl-aldor-scope--node-type call)))
    (should (tl-abn-node-p lambda-type 'Apply))
    (should (eq (cdr (assq 'name (nth 1 lambda-type))) '->))
    (should (eq (tl-abn-id-name call-type) 'Integer))))

(ert-deftest tl-aldor-scope-types-a-record-bracket ()
  "The declared type of a `local' assignment types its bracket value."
  (let* ((tree (tl-aldor-scope-test--tree
                (concat "g(): Integer == {\n"
                        "  local r: Record(a: Integer, b: Boolean) := [7, true];\n"
                        "  r.a\n"
                        "};")))
         (bracket (tl-aldor-scope-test--find
                   tree (lambda (n)
                          (and (tl-abn-node-p n 'Apply)
                               (eq (tl-abn-id-name (nth 1 n)) 'bracket)))))
         (type (tl-aldor-scope--node-type bracket)))
    (should (tl-abn-node-p type 'Apply))
    (should (eq (tl-abn-id-name (nth 1 type)) 'Record))))

(ert-deftest tl-aldor-scope-types-a-union-bracket ()
  "A union bracket inherits the Union declaration of its binding."
  (let* ((tree (tl-aldor-scope-test--tree
                (concat "g(): Boolean == {\n"
                        "  local u: Union(i: Integer, b: Boolean) := [3];\n"
                        "  u case i\n"
                        "};")))
         (bracket (tl-aldor-scope-test--find
                   tree (lambda (n)
                          (and (tl-abn-node-p n 'Apply)
                               (eq (tl-abn-id-name (nth 1 n)) 'bracket)))))
         (type (tl-aldor-scope--node-type bracket)))
    (should (tl-abn-node-p type 'Apply))
    (should (eq (tl-abn-id-name (nth 1 type)) 'Union))))

(ert-deftest tl-aldor-scope-annotates-a-definition ()
  "A function Id carries its name, position and written arrow type."
  (let* ((tree (tl-aldor-scope-test--tree
                "f(x: Integer): Integer == x + 1;"))
         (abn (tl-abn--make :tree tree))
         (f (tl-aldor-scope-test--id tree 'f))
         (syme (tl-abn-id-syme f))
         (type (tl-abn-syme-type abn syme)))
    (should syme)
    (should (eq (tl-abn-syme-name syme) 'f))
    (should (equal (tl-abn-id-srcpos f) '("<t>" 1 0)))
    (should (tl-abn-node-p type 'Apply))
    (should (eq (cdr (assq 'name (nth 1 type))) '->))))

(ert-deftest tl-aldor-scope-annotates-a-parameter-use ()
  "The body use of a parameter resolves to its `Declare' type."
  (let* ((tree (tl-aldor-scope-test--tree
                "f(x: Integer): Integer == x + 1;"))
         (abn (tl-abn--make :tree tree))
         (uses (cl-remove-if-not
                (lambda (id) (eq (tl-abn-id-name id) 'x))
                (tl-aldor-scope-test--ids tree)))
         (typed (cl-remove-if-not
                 (lambda (id)
                   (tl-abn-syme-type abn (tl-abn-id-syme id)))
                 uses)))
    (should (>= (length uses) 2))
    (should typed)
    (dolist (id typed)
      (should (eq (tl-abn-id-name
                   (tl-abn-syme-type abn (tl-abn-id-syme id)))
                  'Integer)))))

(ert-deftest tl-aldor-scope-resolves-a-record-projection ()
  "A `Record' parameter's written type reaches the projection receiver."
  (let* ((tree (tl-aldor-scope-test--tree
                "get(r: Record(a: Integer)): Integer == r.a;"))
         (abn (tl-abn--make :tree tree))
         (r-use (cl-find-if
                 (lambda (id)
                   (and (eq (tl-abn-id-name id) 'r)
                        (tl-abn-syme-type
                         abn (tl-abn-id-syme id))))
                 (tl-aldor-scope-test--ids tree)))
         (type (tl-abn-syme-type abn (tl-abn-id-syme r-use))))
    (should (tl-abn-node-p type 'Apply))
    (should (eq (cdr (assq 'name (nth 1 type))) 'Record))))

(ert-deftest tl-aldor-scope-binds-an-explicit-import ()
  "An import list's written declarations type its later uses."
  (let* ((tree (tl-aldor-scope-test--tree
                (concat "D: with { f: Integer } == add {\n"
                        "  import { g: Integer -> Integer } from Foreign C;\n"
                        "  f: Integer == g 1\n"
                        "};")))
         (use (cl-find-if
               (lambda (id)
                 (and (eq (tl-abn-id-name id) 'g)
                      (equal (nth 1 (tl-abn-id-srcpos id)) 3)))
               (tl-aldor-scope-test--ids tree))))
    (should use)
    (should (tl-abn-id-syme use))
    (should (cdr (assq 'type (tl-abn-id-syme use))))))

(ert-deftest tl-aldor-scope-does-not-close-a-self-reference ()
  "A type that mentions the Id it types is not spliced into a cycle.
`((A: Tuple Type) -> (R: Tuple Type)): with' declares the domain `->'
with a type whose head is `->' itself; attaching that whole type to
the head Id would make the annotation contain its own node."
  (let ((tree (tl-aldor-scope-test--tree
               "((A: Tuple Type) -> (R: Tuple Type)): with == add;")))
    (dolist (id (tl-aldor-scope-test--ids tree))
      (let* ((syme (tl-abn-id-syme id))
             (type (and syme (cdr (assq 'type syme)))))
        (when type
          (should-not (tl-aldor-scope--contains-node-p type id)))))))

(ert-deftest tl-aldor-scope-keeps-a-type-alias ()
  "An Id used in type position resolves to the alias definition."
  (let* ((tree (tl-aldor-scope-test--tree
                (concat "R: with { a: Integer } == add { a: Integer == 1 };\n"
                        "get(r: R): Integer == 1;\n")))
         (abn (tl-abn--make :tree tree))
         (alias-use (cl-find-if
                     (lambda (id)
                       (and (eq (tl-abn-id-name id) 'r)
                            (not (equal (tl-abn-id-srcpos id)
                                        '("<t>" 1 0)))))
                     (tl-aldor-scope-test--ids tree))))
    (should alias-use)
    (should (tl-abn-syme-type abn (tl-abn-id-syme alias-use)))))

(ert-deftest tl-aldor-scope-resolves-a-local-alias-projection ()
  "A local `Rec == Record(...)' alias types its variable and projection."
  (let* ((tree (tl-aldor-scope-test--tree
                (concat "g(): Integer == {\n"
                        "  Rec == Record(a: Integer);\n"
                        "  r: Rec := [7];\n"
                        "  r.a\n"
                        "};")))
         (abn (tl-abn--make :tree tree))
         (alias (tl-aldor-scope-test--find
                 tree (lambda (n)
                        (and (tl-abn-node-p n 'Id)
                             (eq (tl-abn-id-name n) 'Rec)))))
         (proj (tl-aldor-scope-test--find
                tree (lambda (n)
                       (and (tl-abn-node-p n 'Apply)
                            (tl-abn-node-p (nth 1 n) 'Id)
                            (eq (tl-abn-id-name (nth 1 n)) 'r)))))
         (r (tl-aldor-scope-test--find
             tree (lambda (n)
                    (and (tl-abn-node-p n 'Id)
                         (eq (tl-abn-id-name n) 'r)
                         (equal (nth 1 (tl-abn-id-srcpos n)) 4))))))
    (should alias)
    (should (tl-abn-syme-type abn (tl-abn-id-syme alias)))
    (should (eq (tl-aldor-scope-test--type-name
                 (tl-abn-syme-type abn (tl-abn-id-syme r)))
                'Rec))
    (should (eq (tl-aldor-scope-test--type-name
                 (tl-aldor-scope--node-type proj))
                'Integer))))

(ert-deftest tl-aldor-scope-types-numeric-literals-and-assignments ()
  "A numeric literal defaults to MachineInteger and types its assignment.
The Assign node keeps a scope type for later queries, while
`tl-aldor--expr-type-sefo' deliberately returns nil for it, matching
the reference ABN."
  (let* ((tree (tl-aldor-scope-test--tree
                (concat "g(): Integer == {\n"
                        "  x := 0;\n"
                        "  x\n"
                        "};")))
         (abn (tl-abn--make :tree tree))
         (numeric (tl-aldor-scope-test--find
                   tree (lambda (n)
                          (and (tl-abn-node-p n 'Id)
                               (tl-aldor-scope--numeric-id-p
                                (tl-abn-id-name n))))))
         (assign (tl-aldor-scope-test--find
                  tree (lambda (n) (tl-abn-node-p n 'Assign))))
         (use (tl-aldor-scope-test--find
               tree (lambda (n)
                      (and (tl-abn-node-p n 'Id)
                           (eq (tl-abn-id-name n) 'x)
                           (equal (nth 1 (tl-abn-id-srcpos n)) 3))))))
    (should numeric)
    (should assign)
    (should use)
    (should (eq (tl-aldor-scope-test--type-name
                 (tl-aldor-scope--node-type numeric))
                'MachineInteger))
    (should (eq (tl-aldor-scope-test--type-name
                 (tl-aldor-scope--node-type assign))
                'MachineInteger))
    (should-not (tl-aldor--expr-type-sefo abn assign))
    (should (eq (tl-aldor-scope-test--type-name
                 (tl-aldor-scope--node-type use))
                'MachineInteger))
    (should (eq (tl-aldor-scope-test--type-name
                 (tl-abn-syme-type abn (tl-abn-id-syme use)))
                'MachineInteger))))

(ert-deftest tl-aldor-scope-local-bindings-shadow-imports ()
  "A parameter, local declaration or assignment replaces an import.
Later uses see the binding's type, never the imported arrow type."
  (let* ((param-tree
          (tl-aldor-scope-test--tree
           (concat "import { x: Boolean -> Boolean } from Foreign C;\n"
                   "g(x: Integer): Integer == x;")))
         (param-abn (tl-abn--make :tree param-tree))
         (param-uses
          (cl-remove-if-not
           (lambda (n)
             (and (tl-abn-node-p n 'Id)
                  (eq (tl-abn-id-name n) 'x)
                  (equal (nth 1 (tl-abn-id-srcpos n)) 2)))
           (tl-aldor-scope-test--ids param-tree)))
         (assign-tree
          (tl-aldor-scope-test--tree
           (concat "import { x: Integer -> Integer } from Foreign C;\n"
                   "g(): Integer == { x := 0; x };")))
         (assign-abn (tl-abn--make :tree assign-tree))
         (assign-uses
          (cl-remove-if-not
           (lambda (n)
             (and (tl-abn-node-p n 'Id)
                  (eq (tl-abn-id-name n) 'x)
                  (equal (nth 1 (tl-abn-id-srcpos n)) 2)))
           (tl-aldor-scope-test--ids assign-tree)))
         (local-tree
          (tl-aldor-scope-test--tree
           (concat "import { x: Integer -> Integer } from Foreign C;\n"
                   "g(): Boolean == { local x: Boolean := true; x };")))
         (local-abn (tl-abn--make :tree local-tree))
         (local-uses
          (cl-remove-if-not
           (lambda (n)
             (and (tl-abn-node-p n 'Id)
                  (eq (tl-abn-id-name n) 'x)
                  (equal (nth 1 (tl-abn-id-srcpos n)) 2)))
           (tl-aldor-scope-test--ids local-tree))))
    (should (= 3 (length param-uses)))
    (dolist (use param-uses)
      (should (eq (tl-aldor-scope-test--type-name
                   (tl-abn-syme-type param-abn (tl-abn-id-syme use)))
                  'Integer)))
    (should (= 2 (length assign-uses)))
    (dolist (use assign-uses)
      (should (eq (tl-aldor-scope-test--type-name
                   (tl-abn-syme-type assign-abn (tl-abn-id-syme use)))
                  'MachineInteger)))
    (should (= 2 (length local-uses)))
    (dolist (use local-uses)
      (should (eq (tl-aldor-scope-test--type-name
                   (tl-abn-syme-type local-abn (tl-abn-id-syme use)))
                  'Boolean)))))

(ert-deftest tl-aldor-scope-import-from-union-exposes-branches ()
  "`import from Rep' with `Rep == Union(...)' binds each branch member.
The `foo' use resolves through branch domain `A', not through Rep."
  (let* ((tree (tl-aldor-scope-test--tree
                (concat "import from Integer;\n"
                        "A: with { foo: Integer } == add { foo: Integer == 1 };\n"
                        "B: with { bar: Integer } == add { bar: Integer == 2 };\n"
                        "Rep == Union(a: A, b: B);\n"
                        "g(): Integer == { import from Rep; foo };")))
         (use (tl-aldor-scope-test--find
               tree (lambda (n)
                      (and (tl-abn-node-p n 'Id)
                           (eq (tl-abn-id-name n) 'foo)
                           (equal (nth 1 (tl-abn-id-srcpos n)) 5)))))
         (syme (and use (tl-abn-id-syme use))))
    (should syme)
    (should (eq (cdr (assq 'domain syme)) 'a))
    (should (eq (tl-aldor-scope-test--type-name
                 (cdr (assq 'type syme)))
                'Integer))))

(ert-deftest tl-aldor-scope-propagates-record-field-expectations ()
  "A nested bracket sees the field type of the record it builds."
  (let* ((tree (tl-aldor-scope-test--tree
                (concat "g(): Integer == {\n"
                        "  local r: Record(a: Record(x: Integer)) := [[7]];\n"
                        "  r.a.x\n"
                        "};")))
         (brackets
          (tl-aldor-scope-test--nodes
           tree (lambda (n)
                  (and (tl-abn-node-p n 'Apply)
                       (tl-abn-node-p (nth 1 n) 'Id)
                       (eq (tl-abn-id-name (nth 1 n)) 'bracket)))))
         (proj (tl-aldor-scope-test--find
                tree (lambda (n)
                       (and (tl-abn-node-p n 'Apply)
                            (tl-abn-node-p (nth 1 n) 'Apply))))))
    (should (= 2 (length brackets)))
    (dolist (bracket brackets)
      (let ((type (tl-aldor-scope-test--type-name
                   (tl-aldor-scope--node-type bracket))))
        (should (consp type))
        (should (eq (car type) 'Record))))
    (should (eq (tl-aldor-scope-test--type-name
                 (tl-aldor-scope--node-type proj))
                'Integer))))

(ert-deftest tl-aldor-scope-types-tuple-and-condition-assignments ()
  "Tuple assignments bind each target; condition assignments stay visible."
  (let* ((tree
          (tl-aldor-scope-test--tree
           (concat "g(x: Integer, y: Boolean): Boolean == {\n"
                   "  local a: Integer := 0;\n"
                   "  (a, b) := (x, y);\n"
                   "  b\n"
                   "};")))
         (b (tl-aldor-scope-test--find
             tree (lambda (n)
                    (and (tl-abn-node-p n 'Id)
                         (eq (tl-abn-id-name n) 'b)
                         (equal (nth 1 (tl-abn-id-srcpos n)) 4))))))
    (should b)
    (should (eq (tl-aldor-scope-test--type-name
                 (tl-aldor-scope--node-type b))
                'Boolean)))
  (let* ((tree
          (tl-aldor-scope-test--tree
           (concat "g(x: Integer): Integer == {\n"
                   "  if (y := x) > 0 then 0;\n"
                   "  y\n"
                   "};")))
         (ys (tl-aldor-scope-test--nodes
              tree (lambda (n)
                     (and (tl-abn-node-p n 'Id)
                          (eq (tl-abn-id-name n) 'y))))))
    (should (= 2 (length ys)))
    (dolist (y ys)
      (should (eq (tl-aldor-scope-test--type-name
                   (tl-aldor-scope--node-type y))
                  'Integer)))))

(ert-deftest tl-aldor-scope-comma-infers-a-cross-type ()
  "A parenthesised value list has the `Cross' of its component types."
  (let* ((tree (tl-aldor-scope-test--tree
                (concat "g(x: Integer, y: Boolean): Integer == {\n"
                        "  local t := (x, y);\n"
                        "  t.0\n"
                        "};")))
         (comma (tl-aldor-scope-test--find
                 tree (lambda (n)
                        (and (tl-abn-node-p n 'Comma)
                             (not (tl-abn-node-p (nth 1 n) 'Declare)))))))
    (should comma)
    (should (equal (tl-aldor-scope-test--type-name
                    (tl-aldor-scope--infer-type comma nil nil))
                   '(Cross Integer Boolean)))))

(ert-deftest tl-aldor-scope-match-score-discriminates-applied-types ()
  "Matching recurses through applications, `%' and enumeration literals.
Swapped operands of a `Cross' arrow do not tie, `%' is tied to its own
domain, and distinct enumeration constants score differently."
  (let ((entry (tl-aldor-scope--entry 'f nil nil 'import 'd))
        (arrow-a (list 'Apply (tl-abn-id 'Cross)
                       (list 'Apply (tl-abn-id '->)
                             (tl-abn-id 'Integer)
                             (tl-abn-id 'Boolean))
                       (tl-abn-id 'Boolean)))
        (arrow-b (list 'Apply (tl-abn-id 'Cross)
                       (list 'Apply (tl-abn-id '->)
                             (tl-abn-id 'Boolean)
                             (tl-abn-id 'Integer))
                       (tl-abn-id 'Boolean)))
        (enum (lambda (literal)
                (list 'Apply (tl-abn-id 'Enumeration)
                      (list 'Declare (tl-abn-id literal)
                            (tl-abn-id 'Type))))))
    (should (equal (tl-aldor-scope--match-score
                    (tl-abn-id '%) (tl-abn-id 'd) entry nil)
                   '(3)))
    (should-not (tl-aldor-scope--match-score
                 (tl-abn-id '%) (tl-abn-id 'e) entry nil))
    (let ((exact (tl-aldor-scope--match-score
                  arrow-a arrow-a entry nil))
          (swapped (tl-aldor-scope--match-score
                    arrow-b arrow-a entry nil)))
      (should exact)
      (should swapped)
      (should (> (car exact) (car swapped))))
    (should-not (tl-aldor-scope--type-equal-p arrow-a arrow-b))
    (should (= 4 (car (tl-aldor-scope--match-score
                       (funcall enum 'a) (funcall enum 'a) entry nil))))
    (should (= 0 (car (tl-aldor-scope--match-score
                       (funcall enum 'a) (funcall enum 'b) entry nil))))))

(ert-deftest tl-aldor-scope-types-generator-loop-variables ()
  "A generator loop binds its variable to the generated element type."
  (let* ((inside-tree
          (tl-aldor-scope-test--tree
           (concat "P(T: Type): with { generator: % -> Generator T } == add {\n"
                   "  generator(x: %): Generator T == generate { yield x };\n"
                   "  sum(x: %): T == {\n"
                   "    local s: T;\n"
                   "    for v in generator x repeat s := v;\n"
                   "    s\n"
                   "  };\n"
                   "};")))
         (inside-abn (tl-abn--make :tree inside-tree))
         (inside-uses
          (cl-remove-if-not
           (lambda (n)
             (and (tl-abn-node-p n 'Id)
                  (eq (tl-abn-id-name n) 'v)
                  (tl-abn-id-srcpos n)))
           (tl-aldor-scope-test--ids inside-tree)))
         (import-tree
          (tl-aldor-scope-test--tree
           (concat "P(T: Type): with { generator: % -> Generator T } == add {\n"
                   "  generator(x: %): Generator T == generate { yield x };\n"
                   "};\n"
                   "g(q: P Integer): Integer == {\n"
                   "  import from P Integer;\n"
                   "  local s: Integer := 0;\n"
                   "  for v in generator q repeat s := s + v;\n"
                   "  s\n"
                   "};")))
         (import-abn (tl-abn--make :tree import-tree))
         (import-uses
          (cl-remove-if-not
           (lambda (n)
             (and (tl-abn-node-p n 'Id)
                  (eq (tl-abn-id-name n) 'v)
                  (tl-abn-id-srcpos n)))
           (tl-aldor-scope-test--ids import-tree))))
    (should (= 2 (length inside-uses)))
    (dolist (use inside-uses)
      (should (eq (tl-aldor-scope-test--type-name
                   (tl-abn-syme-type inside-abn (tl-abn-id-syme use)))
                  't)))
    (should (= 2 (length import-uses)))
    (dolist (use import-uses)
      (should (eq (tl-aldor-scope-test--type-name
                   (tl-abn-syme-type import-abn (tl-abn-id-syme use)))
                  'Integer)))
    (let ((use (cl-find-if
                (lambda (n)
                  (equal (nth 1 (tl-abn-id-srcpos n)) 7))
                import-uses)))
      (should use)
      (should (eq (tl-aldor-scope-test--type-name
                   (tl-aldor-scope--node-type use))
                  'Integer)))))

(ert-deftest tl-aldor-scope-has-branch-resolves-dynamic-members ()
  "The value of `T has Cat => ...' sees Cat's operations as T's.
The member is marked external with T as its owner so the lowering
keeps the dynamic method name."
  (let* ((tree (tl-aldor-scope-test--tree
                (concat "MyCat: Category == with { f: % -> Integer; };\n"
                        "g(T: Type, v: T): Integer == { T has MyCat => f v; 0 };")))
         (abn (tl-abn--make :tree tree))
         (uses (cl-remove-if-not
                (lambda (n)
                  (and (tl-abn-node-p n 'Id)
                       (eq (tl-abn-id-name n) 'f)
                       (equal (nth 1 (tl-abn-id-srcpos n)) 2)))
                (tl-aldor-scope-test--ids tree)))
         (app (tl-aldor-scope-test--find
               tree (lambda (n)
                      (and (tl-abn-node-p n 'Apply)
                           (tl-abn-node-p (nth 1 n) 'Id)
                           (eq (tl-abn-id-name (nth 1 n)) 'f))))))
    (should (= 1 (length uses)))
    (let ((syme (tl-abn-id-syme (car uses))))
      (should syme)
      (should (eq (cdr (assq 'domain syme)) 't))
      (should (equal (tl-aldor-scope-test--type-name
                      (cdr (assq 'type syme)))
                     '(-> t Integer))))
    (should (eq t (gethash 'f (tl-aldor-scope-external-names))))
    (should (eq (tl-aldor-scope-test--type-name
                 (tl-aldor-scope--node-type app))
                'Integer))))

(ert-deftest tl-aldor-scope-instantiates-parameterized-asy-exports ()
  "A parameterized archive summary substitutes parameters, self and names.
`|#|' reads as the operator `#', while a real `|hash|' keeps its own
name, and importing an instance replaces `T' and `%' with actuals."
  (let* ((dir (make-temp-file "tl-asy-test-" t))
         (tl-aldor-asy-roots (list dir))
         (tl-aldor-asy--index nil)
         (tl-aldor-asy--params-index nil))
    (unwind-protect
        (progn
          (with-temp-file (expand-file-name "d.asy" dir)
            (insert "((|Declare| |D|\n"
                    "  (|Apply| |->|\n"
                    "    (|Declare| |T| |Type|)\n"
                    "    (|Define| (|Declare| () (|With|)) (|Add|)))\n"
                    "  ((|domExports|\n"
                    "    (|Declare| |id| (|Apply| |->| (|Declare| |x| |T|) |T|) ())\n"
                    "    (|Declare| |hash| (|Apply| |->| (|Declare| |x| |%|) |%|) ())\n"
                    "    (|Declare| |#| (|Apply| |->| (|Declare| |x| |%|) |%|) ())))))\n"))
          (should (equal (tl-aldor-asy-domain-params 'D) '(t)))
          (let* ((exports (tl-aldor-asy-exports 'D))
                 (names (mapcar (lambda (entry) (car entry)) exports))
                 (pairs (tl-aldor-asy-exports-with-domain 'D))
                 (entries (tl-aldor-scope--instantiate-asy-entries
                           'd (list 'Apply (tl-abn-id 'd)
                                    (tl-abn-id 'Integer))
                           nil nil))
                 (by-name (lambda (name)
                            (cl-find name entries
                                     :key #'tl-aldor-scope--entry-name)))
                 (id (funcall by-name 'id))
                 (hash (funcall by-name 'hash))
                 (sharp (funcall by-name (intern "#"))))
            (should (memq 'id names))
            (should (memq 'hash names))
            (should (memq (intern "#") names))
            (should (= 3 (length pairs)))
            (should (equal (tl-aldor-scope-test--type-name
                            (tl-aldor-scope--entry-type id))
                           '(-> (Declare x Integer) Integer)))
            (should (equal (tl-aldor-scope-test--type-name
                            (tl-aldor-scope--entry-type hash))
                           '(-> (Declare x (d Integer)) (d Integer))))
            (should (equal (tl-aldor-scope-test--type-name
                            (tl-aldor-scope--entry-type sharp))
                           '(-> (Declare x (d Integer)) (d Integer))))
            (should (eq (tl-aldor-scope--entry-kind id) 'import))
            (should (eq (tl-aldor-scope--entry-domain id) 'd))
            (should (eq (tl-aldor-scope--entry-exporter id) 'd))))
      (delete-directory dir t)
      (setq tl-aldor-asy--index nil
            tl-aldor-asy--params-index nil))))

(provide 'aldor-scope-test)
;;; aldor-scope-test.el ends here
