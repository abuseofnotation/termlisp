EMACS ?= emacs

LOAD_PATH = -L . -L test

.PHONY: test compile gates corpus bench clean

test: clean
	$(EMACS) -Q --batch $(LOAD_PATH) -l test/aldor-test.el \
	  -f ert-run-tests-batch-and-exit

# The standing gates in one command: 0 byte-compile warnings, no new
# checkdoc warning against test/checkdoc-baseline.txt, the reader
# accepts every library file, autoload generation drops no prefix, and
# the kind oracle passes.
gates: clean
	$(EMACS) -Q --batch $(LOAD_PATH) -f batch-byte-compile termlisp*.el
	$(EMACS) -Q --batch $(LOAD_PATH) -l test/gates.el checkdoc
	$(EMACS) -Q --batch $(LOAD_PATH) -l test/gates.el parsecheck
	$(EMACS) -Q --batch $(LOAD_PATH) -l test/gates.el loaddefs
	$(EMACS) -Q --batch $(LOAD_PATH) -l test/aldor-test.el \
	  --eval '(ert-run-tests-batch-and-exit "tl-kind-preserve-oracle-buckets-the-prelude-rules")'

# The corpus gate: every file must parse to the tree `aldor -Fap'
# writes.  The same run lowers, emits and byte-compiles in process and
# reports each refusal by stage and position without aborting; refusals
# are reported limitations (archives supply the remaining names), not a
# failure of this target.  Point TERMLISP_ALDOR_CORPUS at another tree
# instead of the recorded corpus.
corpus: clean
	$(EMACS) -Q --batch $(LOAD_PATH) -l test/corpus.el -f tl-corpus-run

# Parse throughput is not a pass/fail gate; this target prints the
# numbers README.md records so a regression can be seen directly.
bench:
	$(EMACS) -Q --batch $(LOAD_PATH) -l test/aldor-bench.el

compile: clean
	$(EMACS) -Q --batch $(LOAD_PATH) -f batch-byte-compile termlisp*.el

clean:
	rm -f *.elc test/*.elc
