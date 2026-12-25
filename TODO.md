# TODO and decisions

This is the project's non-code record: the gates a change must hold, the
decisions that are settled, and a compact summary of the work that brought
the tree here.  The long round-by-round narratives live in git history.
The source-level macro expansion, written-type, `.asy` export-binding,
inference and corpus lowering halves of the front-end plan are
implemented; what remains is `.ao` archive bodies and refusal of the
constructs outside the supported subset.  Everything landed is pinned
by the gates below.  New work should be added beside the open items
with its acceptance criteria.

## Standing gates

Every committed tree is expected to pass:

- `make test` — the full ERT suite, currently 1219/1219.
- `make gates` — the remaining gates in one command: 0 byte-compile
  warnings, no new normalized checkdoc warning against
  `test/checkdoc-baseline.txt`, the Emacs reader accepts every library
  file, `loaddefs-generate` drops no prefix, and the kind oracle passes.
  Each gate can also run alone:
  - `make compile` — 0 byte-compile warnings.  Every library file also
    byte-compiles clean when it is compiled alone in a fresh Emacs,
    which is the condition native compilation meets.
  - `emacs -Q --batch -L . -L test -l test/gates.el checkdoc` — no new
    warning against the recorded baseline; a warning that stops firing
    is reported so the baseline can be regenerated.
  - `emacs -Q --batch -L . -L test -l test/gates.el parsecheck` — the
    reader accepts the tree.
  - `emacs -Q --batch -L . -L test -l test/gates.el loaddefs` — no
    prefix warning.
  - the kind oracle
    `tl-kind-preserve-oracle-buckets-the-prelude-rules` — every prelude
    type-level rule falls in exactly one of `preserved`, `violated` or
    `cannot-check`, with the violated family pinned by name and count.

`make compile`, `make test` and `make gates` all start with `make clean`;
a stale `.elc` otherwise can hide a red tree.

Termlisp has no external packages.  `Package-Requires` names only Emacs
27.1, the numeric tower uses the Calc that ships with Emacs, and the monads
and category classes are implemented in `termlisp-prelude.tls` itself.  In
particular there is no `cats` dependency: the old `CATS_DIR` load-path hook
and the module that once needed it are gone.

## Decision: unified term graph

Types must be able to contain terms: `n` in `Vec a n`, the Pi-bound `n` in
`(n : Nat) -> Vec a n -> a`, and `n + m` in `Vec a (n + m)` must all have
one established representation.  That representation is a global fork:

- **sexp** keeps the evaluator and `tl-infer` unchanged, but the type layer
  needs a second set of term operations (traversal, substitution, alpha
  equivalence, reduction), and a sexp cannot carry union-find, so
  unification and reduction would each do their own work.
- **node** uses the dormant `tl-node` design and `tl-graph-rewrite`, but
  requires a type-layer evaluator that runs on nodes.

**Decision: every term in the type layer is a `tl-node`.**  The choice is
forced rather than arbitrary:

1. Types are already nodes.  `tl-tcon` and `tl-tarrow` return `tl-node`
   structures, so term nodes extend the existing representation with zero
   conversion; a sexp type layer would be the rewrite.
2. `tl-node` was built for both jobs.  It carries two disjoint groups of
   slots: `var`/`bind`/`rank`/`kind` for unification, and `state`/`memo`
   for rewriting and NbE.  One structure serves both subsystems.
3. The reducer already exists on nodes.  `tl-graph-match`,
   `tl-graph-instantiate` and `tl-graph-rewrite` consume nodes; a sexp
   choice would mean writing matching and instantiation again.
4. The "sexp in, node out" split was the stage's main gap.  Putting terms
   into nodes removes the bridge entirely.

Accepted costs:

- **A type-layer evaluator on nodes is required.**  It is scoped to the
  type layer: `n + m`, type-level lambda beta, and pattern matching over
  environment definitions.  The value evaluator still consumes sexps,
  because it does not need structural equality.
- **R6 performance is unknown.**  Node-based NbE has no established
  benchmark on elisp.

Invariant inherited from R8: **a type constructor's head has exactly one
spelling.**  A constructor reached through variable dereferencing is a leaf
node wrapping a symbol; written directly it is a bare symbol.  Every head
comparison must go through `tl-gnode--head`.

Three consequences recorded with the decision:

|item|action                                                                                                                     |
|----|---------------------------------------------------------------------------------------------------------------------------|
|(a) |`tl-type-parse*` accepts `Pi`, type-level lambda, literals, variables and applications in type position, and produces nodes|
|(c) |the type-layer evaluator runs on nodes: `whnf`, `nf`, `quote`, beta, and matching against environment definitions          |
|(d) |metavariables gain levels and blocked-constraint retry; independent of the representation                                  |

## Decision: no host monad library

The monadic forms (`do`, monadic `let`, `monad-*`), the dictionary-passing
classes (`Functor`, `Applicative`, `Monad`, `Foldable`, `Traversable`,
`Monoid`) and the concrete instances (`Maybe`, `Either`, `List`, `State`,
`Reader`, `Ziplist`, `Set`) are termlisp prelude code.  They are not
delegated to an Emacs Lisp library, and the build no longer looks for one.
The earlier comparison against `cats` was a design reference, not a
dependency; it has been removed from the build and the user-facing docs.

## Completed work

### Stage 5: string and file primitives

- **L1 — one Character representation, one file effect.**  `string-length`,
  `string-ref` and `substring` join the language.  A Character is the
  integer character code the I/O runtime already uses, so `string->list`
  now answers codes and `list->string` consumes them (previously
  single-character Strings).  `substring` takes start and end indices,
  as R6RS does; `read-file` is the whole-file primitive and the
  prelude's `io-read-file` is the IO action built on it, following
  `read-line` / `io-read-line`.  Acceptance: the primitive schemes are
  registered and typecheck, bounds and type errors are tested,
  `list->string` round trips through `string->list`, the IO action
  returns the file contents when run, and a missing file reports
  `read-file:` rather than a host error.
- **L2 — primitives answer data.**  `tl-call-builtin` rejects a host
  function in a primitive's answer and names the primitive, so the one
  leak this stage found (`read-file` returning a lambda) cannot recur
  silently.  Language closures that a primitive passes through, such as
  `seq`'s second argument, stay valid values.  A source test keeps the
  primitive libraries (`termlisp-builtins.el`, `termlisp-io.el`) free of
  closure construction: a primitive that must yield a function leaves
  that to the prelude, where the reader and the typechecker see it.
  Acceptance: the fence reports the rogue builtin by name, pass-through
  is unchanged, and the primitive sources build no closures.
- **L3 — one notation for opaque values.**  `tl-builtin-fn`,
  `tl-closure`, `tl-function`, `tl-partial` and the macro splice register
  a printer in `tl-value-printers`, so `termlisp-value->string`,
  `(format "~a" …)` and `print` agree: `#<primitive +>`, `#<closure>`,
  `#<function>`, `#<partial>`, `#<splice>`.  Neither renderer walks a
  body, an environment or an argument thunk any more, and error messages
  spell a value through the same alist (`tl-value->message`) in the
  builtins, the I/O runtime and the numeric tower, so a wrong-type error
  says `got #<closure>` instead of the struct.  Acceptance: the REPL,
  `format` and `print` agree on every shape, `print` of a closure writes
  only `#<closure>`, and the two wrong-type errors on a closure name the
  shape.
- **L4 — procedure equality is identity.**  `tl-value-equal` keeps
  comparing data structurally, but every procedure representation
  registers in `tl-identity-value-predicates` and compares with `eq`
  instead of walking its body and environment.  A bare builtin resolves
  through a cache, so a primitive is a singleton: `(eq + +)` holds while
  `(eq + -)` does not, and `(lambda (x) x)` mentioned twice is two
  closures.  Acceptance: distinct lambdas, a data cons holding distinct
  lambdas, and two differently named functions are unequal; a bound
  closure equals itself; the primitive cases hold both ways.

### Stage 4: front-end substrate

The parser itself is still `aldor -Fabn`; this stage removes the
low-level plumbing a source parser would otherwise reimplement, and is
the prerequisite for replacing that step.

- **S1 — positions, scanners, ABN construction.**  A position is the
  list `(FILE LINE COLUMN)`, shared with ABN `srcpos`; the reader's
  messages now include the file when `termlisp-parse-file` supplied
  one.  A `tl-source` scanner is a forward-only string cursor exposing
  peek, advance, match, predicate skipping, slicing and positioned
  errors, with no grammar knowledge.  `tl-abn-node`,
  `tl-abn-annotate` and `tl-abn-id` build the node and annotation
  shapes the ABN accessors and the lowerer read.  Acceptance:
  formatting, line/column tracking
  across newlines, skipping, slicing, end of input, positioned errors,
  file-aware reader errors and ABN constructor shapes are tested; the
  existing readers still report `LINE:COLUMN`.

### Stage 5: source parser (P1)

The compiler is still invoked as `aldor -Fabn`.  This stage adds the
lexical and grammatical half of a replacement front end without
changing the lowering path.

- **P1 — Aldor lexer and recursive-descent parser.**
  `termlisp-aldor-lexer.el` turns source into positioned tokens on the
  existing `tl-source` cursor, including `_` escapes, the `0`/`1`
  identifier rule, radix/float/exponent numbers, the scanner's
  leading-dot float state, comments and `#include` skipping.
  `termlisp-aldor-parse.el` ports the grammar layers E3--E15,
  juxtaposition, declarations, blocks and data-flow statements, and
  applies the `abNormal` rewrites inline: definitions become a
  `Declare` plus nested labelled `Lambda`s, bare arguments gain an
  empty `Declare`, a domain-valued body wraps its type in `(With TYPE
  ())`, and `Exit` children of non-sequence nodes are wrapped in a
  singleton `Sequence`.  `tl-aldor-parse-sexpr` erases positions and
  returns the unannotated shape `aldor -Fap` writes.
  Acceptance: token kinds/text/spans, the escape and number rules, the
  normalisation shapes, and an oracle test that compiles every fixture
  with `aldor -Fap` and compares the trees are tested (the oracle skips
  when the toolchain is absent).  The parser targets the `-Fap` stage;
  the lowering still consumes `-Fabn` because it reads inferred syme
  types, so the two cannot be joined until type inference is available
  in the parser.
- **P2 — includer and pile layout.**  `termlisp-aldor-prep.el` mirrors
  `include.c`: `#include`, `#reinclude`, `#includeDir`, the
  `#if`/`#elseif`/`#else`/`#endif` family, `#assert`/`#unassert` and
  `#line`, with a per-line `(FILE LINE)` origin map so a spliced line
  still reports the file it came from.  `#pile` and `#endpile` survive
  as marker tokens.  `termlisp-aldor-linear.el` mirrors `linear.c`: it
  groups tokens into lines, builds the two-dimensional line tree, and
  replaces indentation with `#settab`/`#backset`/`#backtab`, including
  a pile that runs to end of file and braces that suspend piling.
  `tl-aldor-parse--prepare-tokens` applies the reference semicolon
  fixups around `}` before parsing.  The remainder of `syscmd.c` is
  mirrored too: an active `#error` is fatal, `#quit` raises
  `termlisp-aldor-quit`, `#library`/`#libraryDir` are validated and
  recorded when active, and unknown or empty directives are dropped.
  `++`/`+++` lines become pre-/post-document tokens and count as
  non-blank layout lines; the grammar consumes them into
  `Documented`/`DocText` nodes, which normalisation erases to comment
  metadata exactly as `abnDocumented` does.  Acceptance: conditionals,
  assertions, `#line`, include-once/`#reinclude`, `#includeDir`, pile
  markers, sibling and nested layout, a pile body, a missing
  `#endpile`, line breaks inside braces, the post-scan directives, and
  pre-/post-documents are tested; every one of the 88 files in
  `aldor/lib/aldor/src` parses.

  Broader-corpus hardening (still P2): escaped reserved words as
  declarations (`_or`), a bare `with`/`add` type, prefix relations and
  additives (`is(T)`, `-$R(x)`), bare qualified operators (`<$T`), a
  label and its statement on one pile line (`@L72 if ...`), `_` at the
  end of a line, and very long piles all parse.  The 1190 files under
  `aldor/lib` now give 1160 parses and 30 failures.  Thirteen are the
  deliberate scanner/layout error fixtures (tutorial sessions 1--4,
  `bug1154`, `linear1`--`linear3`, `scan0`--`scan3`, `unbal`) that also
  fail the reference `aldor -Fap`; the other seventeen are the
  `debuglib` sources whose active `#else` branch reaches `#error` under
  the default options, which the reference also rejects.  The set of
  files accepted here and accepted by the reference under default
  options therefore coincides, apart from the archive loading that a
  parse-only front end does not perform.

## Plan: compiling the Aldor source tree

The parse stage now accepts all 88 files of the initial corpus, but the
`aldor -Fap` trees still differ because the reference output is emitted
after `macEx` (macro expansion) and the later `abNormal` pass.  Three
tracks separate the parse stage from compiling the tree; A is the pass
just landed, B and C are open.  Each numbered item is an acceptance
criterion.

### A. Text and layout (implemented)

1. The includer selects branches from `#assert` properties, expands
   includes once, honours `#reinclude`, resolves `#includeDir` relative
   to the including file, applies `#line` without losing origins, and
   handles the post-scan commands (`#error`, `#quit`, `#library`,
   `#libraryDir`, unknown directives).
2. The lineariser reproduces `linear.c` for same-indent siblings,
   deeper nesting, dedents, `#pile` to end of file, nested piles,
   braces, and documentation-only lines.
3. Tokens carry the source file, line and tab-expanded column through
   both passes.
4. `tl-aldor-parse-file` parses every file in `aldor/lib/aldor/src`
   without an error.
5. Across the wider `aldor/lib` tree, 1160 of 1190 files parse; the 30
   failures are the scanner/layout error fixtures (tutorial sessions,
   `bug1154`, `linear1`--`linear3`, `scan0`--`scan3`, `unbal`) and the
   `debuglib` sources that hit `#error` under the default options, all
   of which the reference `aldor -Fap` also rejects.  Prefix operators,
   bare qualified operators, pile labels that share a line with their
   statement, `_` line continuations, documentation comments and long
   sibling chains are covered by tests.

### B. Macro expansion and `abNormal` parity

1. `macro { e0; e1 }` splits into one `Macro` node per item;
   `macro a == b` becomes `MDefine`, `macro f(a) == b` becomes
   `MLambda`, and `macro (e where d)` lifts the `where`, as
   `abnMacro` does.
2. `==>` and `+->` macro definitions expand at every use site with
   argument substitution and no variable capture, including recursive
   and nested macro definitions.
3. Macros reachable through an included header (the `aldor.as` `rep`,
   `per`, `Integer`/`Float` and tracing stubs) and through an imported
   library expand to the same tree as the reference.
4. `tl-aldor-parse-sexpr` equals `aldor -Fap` for all 88 corpus files,
   and the corpus harness reports the first difference with file, line
   and the two subterms.
5. A regression test pins macro splitting, `MDefine`/`MLambda`, a
   parameterized macro, a nested `where`, and a macro that expands to a
   block.

### C. Binding, inference and native lowering

1. A scope pass binds every `Id` to a syme with exporter and original
   links, resolving `import from`, qualified `D.op` and parameterized
   domains; an unresolved name is reported with its position, never
   interned silently.
2. Type inference fills the `Declare`, `Apply` and arrow annotations
   the lowering reads, for the subset the corpus uses; a construct
   outside that subset is refused by name with a position.
3. The parser produces the `tl-abn` struct (`tree`, `symes`, `sefos`)
   directly, so `tl-aldor-lower` consumes a locally parsed file with no
   `-Fabn` temporary.
4. `tl-aldor-compile-file` runs prep, lex, layout, parse, scope,
   infer, lower and emit in process; the `aldor -Fabn` shell-out stays
   as an explicit fallback.
5. A corpus target parses and lowers all 88 files, reports every
   refused file by stage and position without aborting the run, and
   byte-compiles the files it accepts; `make test` and `make compile`
   stay green.

### Status at 2026-12-22

The text, layout and grammar tracks (A) are complete.  The in-process
compilation path is also implemented: `tl-aldor-compile-file` accepts
`:parser 'builtin`, runs prep, lex, layout, parse, macro expansion, the
scope pass (`termlisp-aldor-scope.el`), lower and emit, and retries
`-Fabn` under `:fallback`, recording the first failure in
`tl-aldor--last-fallback-reason`.  The built-in and reference lowerings
are compared on fixtures with and without macros, including an
`#include "fricas"` header and macros defined in an included file; the
parse oracle remains `aldor -Fap`.

Status of the B and C tracks:

- **B2 -- macro expansion.**  Implemented in `termlisp-aldor-macro.el`:
  `Macro`/`MDefine`/`MLambda` are recognised, `==>` definitions
  (including the curried form) are normalised by beheading the
  left-hand side, parameters are alpha-converted, and uses are
  substituted in source order.  Expansion descends into definitions,
  lambdas and `where` scopes, follows forward references at the use
  site, rejects recursive expansion and checks arity, and sees macros
  defined in included files.  Macros exported only from `.ao` archives
  are still outside the front end because archives are not loaded.
- **B3 -- type inference.**  The scope pass recovers written `Declare`,
  parameter, local and top-level types, local type aliases, lambda and
  application result types, and the type of a bracket value from its
  declaration; those types feed the five lowering sites inventoried
  below.  It reconstructs the reference reader's `exporter`/`original`
  links, resolves `import from` (block-wide while local declarations
  shadow), qualified `D.op`/`op$D` selections, parameterized domain
  instantiation and the FriCAS prelude/library mapping from installed
  `.asy` summaries.  Member schemes are instantiated and matched with
  structural unification and an occurs check, overloads are scored, and
  aggregate bracket values get dedicated `original`/`exporter` symes.
  An unresolved name is recorded with its source position and never
  interned; an application whose head still has no recoverable type is
  refused by name and position (`tl-aldor--builtin-type-dependency`),
  and constructs outside the supported subset are refused rather than
  guessed.
- **B5 -- full differential corpus.**  Complete for both the parse tree
  and the lowered forms.  `tl-aldor-parse-sexpr` equals `aldor -Fap` on
  all 88 corpus files, and `make corpus` reports the first difference
  with file, position and the two subterms.  The same run lowers the
  reference `-Fabn` ABN of every file and compares it with the built-in
  lowering after normalising fresh generator temporaries; a reference
  file that `-Fabn` cannot lower is reported by stage and does not abort
  the run.  On the latest full run all 88 files parse and lower, emit
  and byte-compile in process; the lowering differential matches on 83
  files with 0 differences and 5 reference failures.  The failures are
  `aldor_gloopd.as` (the reference rejects its `extend List(T)' `<<'
  declaration because `T' lacks `OutputType` or `PrimitiveType'),
  `base/sal_iterable.as` and `base/sal_syntax.as` (the reference
  `aldor.as' fails with `No meaning for identifier Boolean', and
  `sal_syntax.as' then faults), and `lisp/sal_sexpr.as` and
  `util/sal_fname.as` (the reference `aldorio.as' fails on `File' and
  `WriterManipulator').  Lowering resolves exported names from the
  installed `.asy` summaries; `.ao` archive bodies are still not loaded.
  The five failures are recorded by file and reason in `test/corpus.el`;
  the report names the stage and reason for each known file, and a new
  difference is never silently accepted.
- **C1/C2 -- full binding and inference.**  `import from` and
  parameterized domain instantiation resolve in the built-in path,
  drawing exported names and types from installed `.asy` summaries.
  The parse oracle now covers the A1--A4 surface: two domains exporting
  one operation name, a parameterized domain, a category `default`,
  a `D has C` test, `extend D == add`, multi-clause literal patterns,
  `#include "fricas"` (whole expanded tree, not just positions) and
  `+->*`.  The scope regressions also pin local alias lookup, numeric
  literal defaulting, import shadowing, block-level import visibility,
  Union branch imports, bracket expectations and their dedicated syme
  graph, tuple and condition assignments, Cross inference, overload
  scoring, generator element types, FriCAS prelude names and `Integer`
  archive links, structural unification/occurs checks, and unresolved
  name positions.  The remaining differences are `.ao`-only bodies and
  constructs outside the supported subset, not the syntax.
- **C5 -- corpus lowering target.**  `make corpus` parses all 88
  files, runs macro expansion, scope annotation, lowering, emission and
  byte-compilation in process, and reports every refused file by stage
  and position without aborting.  All 88 files currently lower and
  byte-compile against the installed `.asy` exports.  A parse
  difference or parse error fails the target; any refusal is reported
  as a limitation, not a failure.

The property suite (token spans, token roundtrip, parse idempotence, a
seeded punctuation fuzz) and the parse-time guard run under `make test`;
`make bench` prints the recorded 1.21 MB measurement.

Replacing `aldor -Fabn` with a built-in parser requires more than a
tree: the lowering also reads inferred syme types.  All five sites call
`tl-abn-syme-type` (`termlisp-aldor.el`), and each needs a type that a
scope pass over `Declare`/`Define` can reconstruct:

1. `tl-aldor--arrow-branch-index` — the first parameter type of
   a syme's arrow type selects the overloaded clause a call payload
   belongs to.  From the `Declare` of each clause.
2. `tl-aldor--resolve-type-alias` — follows an `Id` type alias
   to a structural type before record/union projection.  From local
   `Declare`/`Define` bindings; no unification is needed.
3. `tl-aldor--expr-type-sefo`, `Id` branch — the static type
   of an identifier used as a payload, bracket argument or projection
   receiver.  From the scope entry for that name.
4. `tl-aldor--expr-type-sefo`, `Apply` branch — the result
   type of the callee's arrow type, or the owner's declaration type
   for an array/record projection.  From the callee's `Declare`.
5. `tl-aldor--union-bracket-tag` — the `original` syme's arrow
   type names the union branch a `bracket` call constructs.  From the
   per-branch `Declare`s of `bracket`, which the parser already sees as
   repeated clauses.

None of the five needs full inference over arbitrary expressions: each
resolves a name to its written declaration, so a scope pass plus alias
lookup suffices.  A construct whose type cannot be recovered (for
example a value produced only by a macro expansion) must be refused by
name and position instead of guessed.

### Stage 3: Aldor front end (A1--A6)

The Aldor parser is reused as-is (`aldor -Fabn`); these items covered the
ABN-to-elisp half of the pipeline.  All six are implemented: their
acceptance tests pass and `make compile` stays at 0 warnings.

- **A1 — domain and category runtime semantics.**  A domain body is
  compiled per instantiation instead of being flattened into one global
  namespace: operations are renamed per instance, a call is resolved
  through the exporter recorded on its syme, category defaults fill
  operations a domain does not define, `import from` and qualified
  `D.op` calls reach the same instance, `D has C` is decided at compile
  time, and parameterized domains are monomorphized.  Acceptance: two
  domains exporting the same operation names do not collide; a
  parameterized domain instantiated at two domains calls each domain's
  own operation; a category `default` body runs; `D has C` is true and
  `D has E` is false for unrelated `E`.
- **A2 — `extend` merges operations.**  `extend D: ... == add { ... }`
  contributes its definitions to `D`'s operation table (and to every
  instantiation of a parameterized `D`).  Acceptance: the extension's
  operations are emitted and callable; no silently dropped definition.
- **A3 — emitter pattern dispatch.**  Multi-clause defines and pattern
  parameters (literals, `_`, constructor patterns, nested patterns,
  guards) emit a real dispatcher instead of signalling.  Acceptance:
  the same name may be defined by clauses with different patterns and
  arities; a call selects the matching clause; a non-matching call
  reports `No applicable clause`.
- **A4 — second check of the lowered IR.**  Before emission, verify the
  IR independently of the Aldor front end: every called name is
  defined or built in, arities match declarations, `Setq` targets are
  bound, constructors get their declared number of fields, and
  `Break`/`Iterate` sit inside a loop.  The `+->*` packed lambda has a
  lexer test and an `aldor -Fap` oracle test, so the parser side of the
  check is covered too.  Acceptance: each defect class has a test that
  fails with a source position, and valid programs are unchanged.
- **A5 — remaining ABN nodes.**  Implement the node kinds Aldor emits
  but the lowering still rejects: `Paren`, `Unit`, `Do`, `Let`,
  `Quote`, `Select`, `Try`/`Except`/`Raise`, `Delay`, `Fluid`, `Free`,
  `Fix`, `Hide`, `Builtin`, `DDefine`, `MDefine`, `MLambda`, `PLambda`,
  `Documented`, `Nothing`, `Never`, `Default`.  Nodes whose semantics
  cannot be represented (foreign imports) are reported with their
  source position and named in the error, never silently dropped.
  Acceptance: a corpus of programs using each node lowers and runs, or
  is refused by name with a position.
- **A6 — generated-code quality.**  Loop lowering must not leave
  unused lexical bindings; a liveness pass removes dead `Let`
  bindings and `Setq`s; simple constant folding removes `if t`/`if
  nil` (including inside a `while` body); every emitted top-level form
  carries the Aldor source position (`file:line:col`), and
  emitter/verifier errors quote it.  Positions are read through the
  first identifier below a non-`Id` node, and definition keys use the
  source position, so two mangled definitions of one reserved name do
  not collide.  Acceptance: the Aldor end-to-end files byte-compile
  without `Unused lexical variable` warnings; folded branches
  disappear; a failing emit names the source position.
- **A7 — remaining control nodes and syme refs.**  `Raise` throws a
  record carrying the exception domain and its category chain; `Try`
  compiles to `Catch`/`Throw`, with `UnwindProtect` for `finally`;
  `Select` evaluates its test once and compares cases with `equal`;
  `Never` aborts, `Nothing` is the absent value, `Except` keeps its
  underlying type, and `Delay` is a memoized thunk (`Force` is the
  internal consumer).  `Quote` stays refused by name because the
  parser never constructs it.  The ABN reader resolves `exporter` and
  `original` syme refs and reads positions through copied symes.
  Acceptance: synthetic lowering tests cover every node, a real
  `axllib` source exercises `try`/`catch`/`finally`/`select`/`never`,
  and the reader accessors are tested.

### Stage 2: defects and System Fω

- **P0-1 — recursion crash in kind inference.**  A recursive `define` under
  `:type-check t` on a bare environment hit `excessive-lisp-nesting`.
  Kind inference now installs a provisional kind on an application while it
  walks that application, reads the assumption back on re-entry, and still
  refuses cycles that need two kinds at once.
- **P1-2 — `termlisp-typecheck-def` return value.**  The driver now really
  returns the environment it checked into; the post-batch hook's value can
  no longer leak out.
- **P2-3 — undocumented accessors.**  `tl-tcon-name`, `tl-tcon-args`,
  `tl-tarrow`, `tl-tint`, `tl-tstring`, `tl-tbool` and `tl-tenv-locals`
  gained docstrings; the mechanical sweep of `types.el` is clean.
- **P1-4 — `termlisp-ir-types` layering.**  `termlisp-eval` requires the IR
  type table, so `(require 'termlisp-load)` alone can typecheck the prelude.
- **P3-5 — `tl-dpo-normalize` adoption.**  It is production code, with
  `tl-nbe-nf`, `tl-reduce-term` and the rewrite-locality trial as callers.
- **P2-6 — `.tls` magic string.**  It says `mode: scheme`, and the prelude
  ships the same line.
- **P2-7 — prefix warning.**  A file-local `autoload-compute-prefixes: nil`
  stops `loaddefs-generate` from reporting the one-character `:` prefix.
- **P1-8 — isolated compilation.**  `declare-function` and reordered flags
  let every library file byte-compile in a fresh process without warnings.
- **P1-9 — REPL electric pairs.**  Every paren character in the REPL syntax
  table now carries its partner, so typing `(` no longer yields `((`.
- **P1-10 — one submission driver.**  `termlisp-eval-submission` and
  `termlisp-read-complete-p` are the front-end API; the REPL, the test
  harness and future front ends share one driver.
- **P1-11 — dead read guard.**  The nonexistent `read-eval` variable and
  its comments were removed; the reader's grammar is the trust boundary.
- **P1-12 — operator runtimes.**  `quo`, `mod`, `cl-gcd`, `^`, `zero?`,
  `even?`, `odd?` and `neq` got runtimes alongside their schemes, plus
  `floor`, `ceiling` and `round`.  The prelude gained the Arithmetic
  section (`abs`, `signum`, `min`, `max`, `square`, `sum`, `product`,
  `gcd`/`lcm`, `quo`/`rem`, `mod`/`div`, and a primitive `factorial`).
- **P1-13 — no host dependency; bigfloat tower member.**  Deleting
  `termlisp-data-reader.el` removed the only `cats` consumer and the last
  entry beyond Emacs in `Package-Requires`.  `Float` became a first-class
  tower member over Calc bigfloats, with a pure Calc session, normalised
  equality and a printer hook.
- **P1-14 — category tower.**  `Monoid`, `Foldable`, `Traversable` and
  `lift-a2` landed in the prelude, with dictionary-passing where a method
  scheme cannot be a class method.  The `cats` surface was compared point
  by point as a design reference, not imported.
- **P1-15 — currying end to end.**  An under-applied function is a
  `tl-partial` value; a later call appends the pending thunks and
  continues.  Surplus arguments flow through an apply frame, so nested
  lambdas and mixed-arity clause sets behave like their arrow types.
  `Ziplist` joined the applicative family.
- **P1-16 — Ziplist Traversable.**  `ziplist-traverse` and `ziplist-mapm`
  walk the wrapped list, with the `ziplist-ap` split keeping the kind
  oracle's verdicts in known families.
- **P1-17 — `load` primitive.**  A termlisp program can load a `.tls`
  file, with forward references inside the file, an isolated coverage
  queue, and the same reader as the host-side loader.
- **P1-18 — transactional loads and `remove`.**  Every load snapshots the
  environment and journals a tree; a failed load installs nothing,
  `remove` restores the snapshot, nested removal is refused by name, and
  the REPL banner lists the loaded files.
- **P1-19 — `provide`/`require`.**  Elisp-style feature names for `.tls`
  libraries, idempotent per environment, recursive requires refused, and
  `remove` matches a feature as well as a path.
- **P1-20 — `Set`.**  The ordered-set.el abstraction, ported as a
  normalised insertion-ordered list: union, intersection, difference,
  symmetric difference, subset/superset/disjoint, with `Foldable` over
  the wrapped list.
- **F1 — kind-preservation checker.**  The kind mirror of the value
  checker freezes a rule's variables as kind metavariables, normalises
  both sides and produces the same three verdicts.
- **F2 — type-level `rewrite`/`reduce`.**  Every admitted type-level rule
  passes the F1 gate and the locality trial before the clause list is
  touched.
- **F3 — prelude type-level rules.**  `vappend` reduces inside its
  signature; `and`/`or` were reformulated without repeated constructor
  positions so every prelude rule returns nil from the locality trial.
- **F4 — Fω expressiveness.**  An arrow written as a kind
  (`(-> * *)`), higher-kinded parameters with `(NAME : KIND)`,
  type-level lambda application, open terms, and binder equality with and
  without an environment.
- **F5 — documentation and gates.**  The README gained the System Fω
  section; the kind oracle joined the standing gates; the false infix
  kind spelling was corrected.
- **F6 — locality is containment alone.**  Identification left
  `tl-dpo-gluing`, the `trans` exemption was deleted, and a rewrite that
  repeats a subterm is admitted; dangling and kind refusals remain.

### Later rounds

- **Monadic verbs, lambda patterns, dictionary generalization.**  Added
  `monad-when`; lambda parameters read as patterns; a dictionary built
  only from syntactic values generalizes under the value restriction, so
  the same dictionary can serve two value types.
- **Patterns in monadic `let`, top-level `.tls` loading.**  Monadic and
  ordinary `let` bindings accept patterns.  The elisp `load-read-function`
  routing this round added was later removed by the reader round.
- **The term-lisp reader and Lux-style macros.**  A reader over the
  language's own grammar and one loading path replaced the elisp macro
  layer; `(macro ...)` pattern and function forms, quoted code, `splice`,
  `gensym`, `macroexpand` and the `code-*` helpers arrived; `when` and
  `unless` entered the prelude.
- **Idris2-style sugar.**  `case` became a core form with the
  `(PAT => BODY)` spelling; `let*`, `if-then-else` and the `assert` family
  followed.  Gate: 825 tests.
- **R6RS-style numeric tower and variadic operators.**  Predicates,
  accessors, exact division, rationals, complexes, bigfloats, reader
  literals, printing and the standard conversions; `+`, `-`, `*`, `/`,
  comparisons, `min`, `max`, `gcd`, `lcm`, `append` and friends accept
  Scheme operand counts, with two-operand calls still curried.  Gate: 912
  tests.
- **R6RS mantissa widths.**  `x|p` literals round to a p-bit
  significand (exact under `#e`); `number->string` takes the standard's
  precision argument, printing the least width that round-trips and the
  fewest decimal digits; subnormals print their width by default; and
  the `s`/`f`/`d`/`l` exponent markers are recognised.  Doubles and
  bigfloats take Chez/Calc-style exponential notation once the leading
  digit reaches the tenth power of the radix or falls below the minus
  third, with the exponent spelled in that radix and, for a bigfloat,
  no bound on its size.  Gate: 1036 tests.
- **Variadic lambda parameters.**  Dotted rest (`(a b . rest)`), the
  explicit `(:rest rest)` and a bare symbol parameter list collect the
  remaining arguments as a homogeneous termlisp `List`.  A distinct `->*`
  type marks the fixed domains; exactly the fixed arguments is an empty
  tail, fewer is still partial.  Gate: 933 tests at the time;
  921 after the treematch workload was removed.

## Known limitations

These are recorded rather than scheduled.

- **Whole-file and submission inference diverge.**  The same
  `state-lift-a2` body infers the sound threading when submitted alone but
  loses element threading when loaded with the whole prelude.
  `state-lift-a2` and `ziplist-lift-a2` carry explicit signatures to pin
  what their bodies implement; the batch-generalization divergence is left
  to the engine.
- **An applied type variable cannot unify with an arrow.**  An elided
  dictionary `lift-a2` call therefore cannot take State or Reader
  arguments (their values are functions); call `state-lift-a2` or
  `reader-lift-a2` directly.
- **Fixed-arity builtins do not curry.**  `(+ 1)` reports
  `+ expects 2 arguments, got 1`, while defined functions and constructors
  answer `#<partial>`.  This is why the lift implementations call their
  binary function in one application.
- **A strict `foldr` cannot express early-exit search.**  There is no
  `find` over the generic fold for that reason, and no First-style monoid.
- **No vector instances.**  Termlisp has no vector type to instantiate the
  category classes at.
- **`first` yields its stored thunk.**  Nesting it directly in a strict
  builtin can report `expected a number, got #s(tl-thunk ...)`; use
  `head` or `foldl` where an already-forced value is needed.
- **Stage 4 is out of scope.**  Quantitative type theory, universe levels,
  totality checking and general proof search would rewrite the type layer;
  they are decisions, not gaps.
- **`subst` and primitive `rewrite` stay out of the core.**  Both are
  already inference rules over `Eq`, `Refl`, `sym` and `trans`; top-level
  `rewrite` extends definitions and is gated, not a new logic.
