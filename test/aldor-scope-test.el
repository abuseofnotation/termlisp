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

(provide 'aldor-scope-test)
;;; aldor-scope-test.el ends here
