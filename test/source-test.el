;;; source-test.el --- tests for positions, scanning and ABN construction -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Code:

(require 'ert)
(require 'termlisp)

;;; Positions

(ert-deftest tl-source-position-shape-and-format ()
  "A position is (FILE LINE COLUMN), and its text form drops a nil file."
  (let ((pos (tl-source-position "a.as" 3 7)))
    (should (tl-source-position-p pos))
    (should (equal (tl-source-position-file pos) "a.as"))
    (should (= (tl-source-position-line pos) 3))
    (should (= (tl-source-position-column pos) 7))
    (should (equal (tl-source-position-string pos) "a.as:3:7"))
    (should (equal (tl-source-position-string (tl-source-position nil 3 7))
                   "3:7")))
  (should-not (tl-source-position-p '("a.as" 3)))
  (should-not (tl-source-position-p '("a.as" 3 7 9)))
  (should-not (tl-source-position-p '("a.as" "3" 7))))

;;; Scanning

(ert-deftest tl-source-scanner-tracks-line-and-column ()
  "Advancing updates the index, and a newline resets the column."
  (let ((source (tl-source-from-string "ab\ncd" "x.as")))
    (should (eq (tl-source-peek source) ?a))
    (should (eq (tl-source-peek source 2) ?\n))
    (should (equal (tl-source-point source) '("x.as" 1 0)))
    (tl-source-advance source)
    (tl-source-advance source)
    (should (equal (tl-source-point source) '("x.as" 1 2)))
    (tl-source-advance source)
    (should (equal (tl-source-point source) '("x.as" 2 0)))
    (should (tl-source-match source "cd"))
    (should (tl-source-eof-p source))
    (should-not (tl-source-match source "cd"))
    (should (equal (tl-source-point-string source) "x.as:2:2"))))

(ert-deftest tl-source-scanner-skips-and-slices ()
  "Skipping moves the cursor; slicing reads by absolute index."
  (let ((source (tl-source-from-string " \tfoo(1)")))
    (should (= (tl-source-skip-chars source " \t") 2))
    (should (= (tl-source-skip-while
                source (lambda (char) (and (>= char ?a) (<= char ?z))))
               3))
    (should (equal (tl-source-peek-string source 3) "(1)"))
    (should (equal (tl-source-slice source 2 5) "foo"))
    (should (= (tl-source-index source) 5))
    (should-not (tl-source-peek-string source 9))))

(ert-deftest tl-source-scanner-stops-at-the-end ()
  "Advancing past the end yields nil instead of moving or signalling."
  (let ((source (tl-source-from-string "a")))
    (should (eq (tl-source-advance source) ?a))
    (should-not (tl-source-advance source))
    (should (= (tl-source-index source) 1))
    (should (tl-source-eof-p source))))

(ert-deftest tl-source-error-names-file-line-column ()
  "A scanner error carries the file, line and column of the cursor."
  (let* ((source (tl-source-from-string "ab" "x.as"))
         (_ (tl-source-advance source))
         (err (should-error (tl-source-error source "bad %s" "token")
                            :type 'termlisp-parse-error)))
    (should (string-match-p "x.as:1:1: bad token"
                            (error-message-string err)))))

(ert-deftest tl-source-from-file-reads-contents ()
  "A file scanner keeps the file name for its position and errors."
  (let ((file (make-temp-file "tl-source-test" nil ".txt")))
    (unwind-protect
        (progn
          (with-temp-file file (insert "x\ny"))
          (let ((source (tl-source-from-file file)))
            (should (equal (tl-source-file source) file))
            (should (equal (tl-source-string source) "x\ny"))
            (should (equal (tl-source-point source) (list file 1 0)))))
      (delete-file file))))

;;; The reader reports the file when it has one

(ert-deftest tl-reader-reports-file-when-parsing-a-file ()
  "`termlisp-parse-file' names the file; an anonymous string still does not."
  (let ((file (make-temp-file "tl-reader-test" nil ".tls")))
    (unwind-protect
        (progn
          (with-temp-file file (insert "(a\n  #(1))"))
          (let ((err (should-error (termlisp-parse-file file)
                                   :type 'termlisp-parse-error)))
            (should (string-match-p (concat (regexp-quote file) ":2:2")
                                    (error-message-string err))))
          (let ((err (should-error (termlisp-parse "(a\n  #(1))")
                                   :type 'termlisp-parse-error)))
            (should (string-match-p "2:2" (error-message-string err)))
            (should-not (string-match-p (regexp-quote file)
                                        (error-message-string err)))))
      (delete-file file))))

;;; ABN construction

(ert-deftest tl-abn-constructors-build-resolved-nodes ()
  "`tl-abn-id' produces the shape the reader splices symes into."
  (let* ((pos (tl-source-position "a.as" 2 3))
         (id (tl-abn-id 'f pos))
         (node (tl-abn-node 'Define id (tl-abn-node 'LitInteger "1"))))
    (should (tl-abn-node-p id 'Id))
    (should (eq (tl-abn-id-name id) 'f))
    (should (equal (tl-abn-id-srcpos id) pos))
    (should (eq (car node) 'Define))
    (should (= (length (cdr node)) 2))
    (should (eq (tl-abn-id-name (nth 1 node)) 'f))
    (should-not (tl-abn-id-srcpos (tl-abn-id 'g)))))

(ert-deftest tl-abn-annotate-replaces-one-key ()
  "Annotating twice replaces the field instead of stacking copies."
  (let* ((id (tl-abn-annotate (tl-abn-id 'f) 'type 't1))
         (id2 (tl-abn-annotate id 'type 't2)))
    (should (equal (assq 'type (cdr id2)) '(type . t2)))
    (should (= (length (cdr id2)) 2))))

(provide 'source-test)
;;; source-test.el ends here
