;;; aldor-perf-test.el --- parse-time regression guard for the Aldor front end -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; `make bench' measures a one-megabyte source and prints the elapsed
;; time; the ERT guard below keeps a smaller sample in the normal test
;; run so a quadratic regression fails loudly.  The bound is generous
;; because the test also runs on slow CI machines.

;;; Code:

(require 'ert)
(require 'termlisp)
(require 'termlisp-aldor-parse)

(defun tl-aldor-perf-test--source (lines)
  "Return a LINES-line Aldor source of ordinary definitions."
  (with-temp-buffer
    (dotimes (i lines)
      (insert (format "p%d: Integer == %d;\n" i i)))
    (buffer-string)))

(ert-deftest tl-aldor-perf-parses-a-large-file ()
  "A 256 KB source parses in well under a minute."
  (let* ((source (tl-aldor-perf-test--source 11000))
         (start (float-time))
         (tree (tl-aldor-parse-string source "<perf>"))
         (elapsed (- (float-time) start)))
    (should (> (length source) 250000))
    (should (tl-abn-node-p tree 'Sequence))
    (should (< elapsed 60.0))))

(provide 'aldor-perf-test)
;;; aldor-perf-test.el ends here
