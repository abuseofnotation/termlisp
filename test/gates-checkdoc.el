;;; gates-checkdoc.el --- run checkdoc over files named on the command line -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; A child Emacs started by `test/gates.el' runs this file so checkdoc's
;; warnings can be captured from stderr; checkdoc writes them through a
;; subr, so they cannot be collected by advising a Lisp function.

;;; Code:

(require 'checkdoc)

(dolist (file command-line-args-left)
  (checkdoc-file file))

;;; gates-checkdoc.el ends here
