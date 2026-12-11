;;; aldor-bench.el --- measure Aldor front-end throughput -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; Run with `make bench'.  It prints the wall time for a source of at
;; least one megabyte plus tokens per second, so a change can be
;; compared with the number recorded in README.md.

;;; Code:

(require 'termlisp)
(require 'termlisp-aldor-parse)

(let* ((lines 43000)
       (start (float-time))
       source
       tokens
       tree)
  (with-temp-buffer
    (dotimes (i lines)
      (insert (format "bench%d: Integer == %d;\n" i i)))
    (setq source (buffer-string)))
  (let ((tokens-start (float-time)))
    (setq tokens (tl-aldor-tokenize source "<bench>"))
    (message "tokenize: %.2fs, %d tokens"
             (- (float-time) tokens-start) (length tokens)))
  (let ((parse-start (float-time)))
    (setq tree (tl-aldor-parse-string source "<bench>"))
    (message "parse:    %.2fs"
             (- (float-time) parse-start)))
  (message "total:    %.2fs for %.2f MB (%d top-level items)"
           (- (float-time) start)
           (/ (length source) 1048576.0)
           (length (cdr tree))))

;;; aldor-bench.el ends here
