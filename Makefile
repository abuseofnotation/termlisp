EMACS ?= emacs

LOAD_PATH = -L . -L test

.PHONY: test compile gates bench clean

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

# Parse throughput is not a pass/fail gate; this target prints the
# numbers README.md records so a regression can be seen directly.
bench:
	$(EMACS) -Q --batch $(LOAD_PATH) -l test/aldor-bench.el

compile: clean
	$(EMACS) -Q --batch $(LOAD_PATH) -f batch-byte-compile termlisp*.el

clean:
	rm -f *.elc test/*.elc
