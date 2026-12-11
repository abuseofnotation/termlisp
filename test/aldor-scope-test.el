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

(ert-deftest tl-aldor-scope-keeps-a-type-alias ()
  "An Id used in type position resolves to the alias definition."
  (let* ((tree (tl-aldor-scope-test--tree
                (concat "R: with { a: Integer } == add { a: Integer == 1 };\n"
                        "get(r: R): Integer == 1;\n")))
         (abn (tl-abn--make :tree tree))
         (alias-use (cl-find-if
                     (lambda (id)
                       (and (eq (tl-abn-id-name id) 'R)
                            (not (equal (tl-abn-id-srcpos id)
                                        '("<t>" 1 0)))))
                     (tl-aldor-scope-test--ids tree))))
    (should alias-use)
    (should (tl-abn-syme-type abn (tl-abn-id-syme alias-use)))))

(provide 'aldor-scope-test)
;;; aldor-scope-test.el ends here
