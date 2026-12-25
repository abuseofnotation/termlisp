> Disclaimer: This project is at an early stage, many things may not work.

# term-lisp

<!--toc:start-->
- [term-lisp](#term-lisp)
  - [Design charter](#design-charter)
    - [One term representation](#one-term-representation)
    - [What that buys the language](#what-that-buys-the-language)
    - [What it costs](#what-it-costs)
    - [How far elisp can carry it](#how-far-elisp-can-carry-it)
  - [Syntax](#syntax)
    - [Literals and the reader](#literals-and-the-reader)
    - [Top-level forms](#top-level-forms)
    - [Expressions](#expressions)
    - [Loading a .tls file](#loading-a-tls-file)
    - [Macros](#macros)
    - [Patterns](#patterns)
    - [Types](#types)
    - [Kinds](#kinds)
    - [System Fω](#system-fω)
    - [Options](#options)
  - [Using the library](#using-the-library)
  - [Debugging](#debugging)
    - [The REPL](#the-repl)
    - [The error model](#the-error-model)
    - [What the messages look like](#what-the-messages-look-like)
    - [Diagnostic knobs](#diagnostic-knobs)
    - [Holes](#holes)
    - [Inspecting values and types](#inspecting-values-and-types)
    - [A working order](#a-working-order)
    - [Writing a minimal repro](#writing-a-minimal-repro)
  - [Extending termlisp from Emacs Lisp](#extending-termlisp-from-emacs-lisp)
    - [A builtin and its type](#a-builtin-and-its-type)
    - [Rewrite rules](#rewrite-rules)
    - [Hooking reduction](#hooking-reduction)
    - [The environment](#the-environment)
    - [Batch hooks](#batch-hooks)
  - [Metaprogramming](#metaprogramming)
    - [Reading, building, evaluating](#reading-building-evaluating)
    - [Emitting Emacs Lisp](#emitting-emacs-lisp)
    - [The Aldor front end](#the-aldor-front-end)
    - [I/O](#io)
  - [Reporting bugs](#reporting-bugs)
  - [Project layout](#project-layout)
    - [Branches](#branches)
    - [Dependencies](#dependencies)
  - [Development](#development)
  - [Scope](#scope)
  - [License](#license)
<!--toc:end-->

term-lisp is a language for *term* *lis*t *p*rocessing with first-class
pattern matching, lazy evaluation, tail-call optimization, static types,
type classes, and monads. It is implemented in Emacs Lisp as an embedded
library — no external runtime, no build step, and one optional dependency.

It is also an experiment: how much of a real language can be built on top
of elisp, and where does elisp stop being able to carry it?

## Design charter

### One term representation

The whole design rests on a single decision, recorded in `TODO.md` under
the heading `Decision: unified term graph`: **everything that is a term is
a `tl-node`, and there is no second representation anywhere.** Terms,
types and kinds all live in one graph.

That decision is forced before it is chosen. A type must be allowed to
contain terms — `Vec a n` indexes by a term `n`, `(n : Nat) -> Vec a n -> a`
binds one, `Vec a (n + m)` contains one that must still reduce. So every
term that can appear in a type needs a representation already picked, and
picking anything else means writing traversal, substitution, alpha
equivalence and reduction twice, once for terms and once for types.

`tl-node` is built for both jobs at once. It carries two disjoint groups of
slots (`termlisp-graph.el`):

| purpose | slots |
|---|---|
| unification (union-find) | `var` `bind` `rank` `kind` |
| reduction (rewriting / NbE) | `state` `memo` |

One struct serves two subsystems, so the unifier and the normaliser share
the graph instead of translating between two copies of it. The reducer was
already written on nodes before the decision was made, so taking it cost no
second implementation.

`memo` is where a reduction is recorded rather than installed. A reduct is
written to the redex root's `memo`, and every holder reaches it through
that one indirection, so a node hash-consing made one is reduced once and
stays one node instead of splitting into two spellings of the same term.
`state` marks the nodes a walk is inside, which is how a cyclic graph
terminates.

The structural invariant that follows is worth knowing when reading the
code: a type constructor's head has exactly one spelling, so head lookups
always go through `tl-gnode--head` rather than reading the slot directly.

### What that buys the language

Because unification and reduction share the graph, a signature's `plus n m`
can unfold *while its type is being compared with another*. That single
property is what makes indexed families work at all:

```lisp
(datatype (Vec a n)
  (VNil : (Vec a Zero))
  (VCons a (Vec a n) : (Vec a (Succ n))))
```

`Vec : * -> Nat -> *`, and `Vec Int String` is rejected at the declaration
rather than left as a case somebody forgot to rule out. The same idea
carries into the propositional layer as `(datatype (Eq a) (Refl : (Eq a)))`.

### What it costs

Two things, both accepted rather than solved:

- The type layer needs its own evaluator running over nodes. There is no
  cheap path from "the typechecker wants to compare two types" back to a
  term-level result.
- NbE performance on elisp has never been benchmarked. Normalisation is
  exact, and exactness is not free.

### How far elisp can carry it

The boundary the project is probing, concretely:

- Hindley–Milner inference, dictionary-passing type classes, kind inference
  with dependent kinds, and exhaustiveness checking — all in elisp.
- An explicit CEK machine with memoized thunks, so forcing a
  variable-bound thunk and function application are both tail steps. Deep
  tail recursion does not grow the Emacs stack. Applying a function to
  fewer arguments than it binds yields the pending application itself,
  the runtime matching the curried arrows of the type language; surplus
  arguments run the callee and apply what comes out the rest.
- Unification by union-find over the same nodes the evaluator rewrites.
- An Aldor front end compiling down to elisp, with self tail calls turned
  into loops.
- About 12,000 lines of elisp, byte-compiling clean on Emacs 27.1 and
  later, with a single optional dependency.

## Syntax

### Literals and the reader

Top-level forms are S-expressions read with the **term-lisp reader**, not
the Emacs Lisp reader (`termlisp-reader.el`). It knows exactly the
grammar the language has:

| form | meaning |
|---|---|
| `42`, `-7`, `0.5`, `1e2` | numbers; a leading `-` is a sign |
| `1/2`, `-3/6` | exact rationals, normalised on reading (`2/4` reads as `1/2`) |
| `1+2i`, `-3/4i`, `+i`, `-i` | rectangular complex numbers; a bare `i` stays a symbol because programs use it as a variable |
| `"text"` | a string, with `\n`, `\t`, `\r`, `\f`, `\v`, `\a`, `\b`, `\e`, `\0`, `\\`, `\"` and `\xHH` escapes |
| `foo`, `+`, `?N`, `pair?` | a symbol (`+5` is a symbol, not the number five) |
| `(...)` | a list; `()` is nil, the empty code list |
| `'F`, `` `F ``, `,F`, `,@F` | quote, quasiquote, unquote and unquote-splicing |

Comments run from `;` to end of line. Whitespace is any C0 control or
NBSP. Anything else is a parse error: in particular there are **no**
vectors or square brackets, records (`#s(...)`), character literals
(`?a` is the symbol `?a`), uninterned symbols (`#:foo`), `#'` function
quotes, label syntax (`#1=`) or read-time evaluation (`#.`). The reader
has no `#` dispatch at all, so there is no switch to disable and nothing
to bound: the grammar is the whole of what reading does, and reading is
therefore safe for untrusted source.

Two consequences are worth stating plainly. There is no dotted-pair
syntax in source — code lists are built with `cons`/`code-cons` by a
macro, not written with a dot — and `?N` can now name a type variable
instead of being an Emacs character literal.

The reader's output is also the language's code representation (see
[Macros](#macros)): numbers, strings, symbols and conses are what a
quotation returns and what the expander consumes.

### Top-level forms

The evaluator dispatches top-level forms in `tl-eval-top`
(`termlisp-eval.el:1000`):

| form | meaning |
|---|---|
| `(define x VALUE)` | define a value |
| `(define (f PATTERN...) BODY)` | define a function: patterns plus **one** body form |
| `(rewrite (NAME PATTERN...) BODY)` | extend an existing function with one clause — refused unless `tl-preserve-check` accepts the rule |
| `(datatype open NAME (Ctor TYPE...) ...)` | declare a datatype |
| `(datatype (NAME PARAM...) (Ctor TYPE...) ...)` | declare a parameterised datatype |
| `(datatype-extension NAME (Ctor TYPE...) ...)` | add constructors to an open datatype |
| `(: name TYPE)` | declare a signature for `name` |
| `(do ...)` | desugar to `bind`/`return` before anything else runs |
| `(class ...)` / `(instance ...)` | declare a type class and an instance |
| `(macro ...)` | declare a macro; consumed by expansion, so it produces no value |
| anything else | evaluated as an expression |

Three details that the table alone will not tell you.

**A body is a single form.** Everything after it is read and then thrown
away. `(define (g x) (+ x 1) (+ x 2)) (g 9)` returns `10`, not `3` — the
second expression is never seen. Wrap extra expressions in `do`.

**`(: name TYPE)` is keyed by name, not by position.** The signature
belongs to whatever `define` uses that name, wherever each appears in the
input; `(: h Int)` before or after `(define (h y) y)` refers to the same
`h`, and `(: h Int)` alongside `(define (k x) x)` is simply unused. It is
also only *consulted* when `:type-check` or `:elaborate` is on — with
neither, `:` evaluates to `nil` and nothing is checked.

**`class` and `instance` are not exclusive to `:elaborate`.**
`tl-elaborate-form` (`termlisp-elaborate.el:187-188`) does handle them,
and so are constrained `define`s — `:elaborate` is what turns a method
call site into a dictionary lookup. But `tl-typecheck-form`
(`termlisp-types.el:2346-2347`) handles them too, so `:type-check` alone
will parse and register them. With *neither* flag set they do not fail;
they fall through to the expression branch and come back as an inert
list, silently.

One more thing happens before all of this: a form containing a hole never
reaches the evaluator at all. It signals `termlisp-hole` first, whatever
the options (see [Holes](#holes)).

Finally, **one input is one unit.** A `define` may mention a name
declared by a *later* form in the same string, file or REPL submission —
`termlisp-eval` collects the forward names first
(`termlisp-eval.el:1051`), and so does the checker
(`termlisp-types.el:2355`). Order within a file therefore does not have
to be topological, and a signature may follow the definition it
describes. When the unit ends, every use made of a forward name is
linked to the definition it waited for: each use sees the scheme's real
type, so a forward-referencing definition is as constrained as one
written after its dependencies, and a use that does not fit its
definition is a type error naming it. A name no form declares remains
an error at the point it is mentioned.

A definition is *a list of patterns plus a body*, not a lambda applied to
patterns. A `define` is not a lambda applied to patterns; `case` is the
expression-level matcher and is described under
[Expressions](#expressions):

```lisp
(datatype Bool (True) (False))
(define (if (True) a b) a)
(define (if (False) a b) b)
```

A datatype may declare `open`, in which case constructors can be added
later, and a failed match is a runtime error:

```lisp
(datatype open Expr (Lit Int))
(datatype-extension Expr (Add Expr Expr))
```

Under `:coverage` an open datatype's constructor column **cannot be
enumerated**, so a match on it cannot be *proved* complete by listing
constructors — though a catch-all row still completes it, which makes it
the only way to do so. What `open` rules out is completeness by
exhaustion, not completeness.

A constructor may declare its own result type after `:`, which is how the
indices above become part of the type rather than something the caller
keeps straight. Ordinary datatypes are untouched by any of this:
`(datatype Maybe (Nothing) (Just a))` still infers `Just : ∀a. a -> Maybe a`.

### Expressions

Application is the ordinary `(f a b)`. Beyond it there are eight forms,
all handled by `tl-run` (`termlisp-eval.el:561`):

| form | meaning |
|---|---|
| `(lambda (PAT ...) BODY)` | a function; each parameter is a pattern |
| `(let ((PATTERN V) ...) BODY)` | **parallel** bindings, then `BODY` |
| `(let MONAD ((PATTERN E) ...) BODY)` | **sequential** monadic bindings, then a monadic `BODY` |
| `(do (x <- EXPR) ... EXPR)` | monadic sequencing; a final `(return EXPR)` is optional |
| `(case EXPR [of] (PATTERN BODY) ...)` | pattern match on a value; `(PATTERN => BODY)` is the Idris2 clause spelling |
| `(list a b c)` | sugar for `(Cons a (Cons b (Cons c Nil)))` |
| `(reduce TERM)` | unfold `TERM` under the environment's rewrite rules — the term is read as a term, not evaluated |
| `(if COND A B)` | not a form — `if` is an ordinary multi-clause function |

A `lambda` reads its parameters exactly as a `define` reads its clause
parameters, so a parameter can destructure its argument:

```lisp
((lambda ((Just x)) (+ x 1)) (Just 2))        ; 3
((lambda ((Pair x y)) (Pair y x)) (Pair 1 2)) ; (Pair 2 1)
((lambda (Nothing) 0) Nothing)                ; 0
```

A parameter pattern that does not match its argument is a runtime
`No matching clause` error, just as a non-matching `define` clause is.

A parameter list may also end in a dotted tail, Scheme's rest parameter:

```lisp
(define (collect a . rest) (Cons a rest))
(collect 1 2 3)              ; (Cons 1 (Cons 2 (Cons 3 Nil)))
((lambda xs xs) 1 2)         ; (Cons 1 (Cons 2 Nil))
```

The tail is an ordinary homogeneous `List`, not the raw syntax list a
macro's `(:list NAME)` receives, so `foldl`, `length` and the rest of the
list library apply to it. `(a b (:rest rest))` is the explicit spelling
and means the same as `(a b . rest)`. The function's type is
`a -> b -> (Rest r) -> c`; a signature may write that directly, and the
body sees `rest : List r`. Supplying exactly the fixed arguments is a
call with an empty tail, not a partial application; supplying fewer is
still partial.

An ordinary `let` reads its binding names the same way, so a binding can
destructure the value on its right:

```lisp
(let (((Pair x y) (Pair 1 2))) (Pair y x))   ; (Pair 2 1)
(let (((Just n) (Just 41))) (+ n 1))         ; 42
(let ((_ (Pair 1 2))) 0)                     ; 0
```

A plain name still keeps let-polymorphism under the value restriction; a
compound pattern binds its variables monomorphically, exactly as the
lambda parameters the evaluator lowers it to would.

**`let` bindings do not see each other.** They are all evaluated outside
the new scope, so the second binding cannot use the first:

```lisp
(let ((x 1) (y (+ x 1))) y)   ; Unknown symbol: x
(let ((x 1) (y 2)) (+ x y))   ; 3
```

Write a `let` per step if you need sequencing, or use `do`. `BODY` may
contain several expressions; the last one is the value.

**`case` matches an expression.** A definition's clauses match its
arguments; `case` does the same for one value inside any expression:

```lisp
(case (Just 1) ((Just x) (+ x 1)) (Nothing 0))   ; 2
(case (Cons 1 (Cons 2 Nil)) (Nil 0) ((Cons x xs) x)) ; 1
```

The Idris2 spelling is accepted too, with `of` after the scrutinee and
`=>` inside each clause:

```lisp
(case (Just 2) of
  ((Just x) => (* x 2))
  (Nothing  => 0))                                ; 4
```

The scrutinee is inferred once, each pattern is checked against that
type, and every clause body must agree on the result type. A failed
match is the same runtime `No matching clause` error a `define` clause
reports. `case` is a form rather than a macro because its alternatives
are patterns, not expressions; a macro would have to quote and re-read
them. `BODY` is a single expression, as in a `define` clause.

**`do` and the monad dictionary.** Every step is `(NAME <- EXPR)` or a
bare action, and the last statement is the block's result — `(return
EXPR)` is optional:

```lisp
(do (x <- (Just 1)) (y <- (Just 2)) (return (+ x y)))   ; (Just 3)
(do (x <- (Just 1)) (Just (+ x 1)))                     ; (Just 2)
(do Nothing)                                            ; Nothing
```

A type-directed `do` with bindings runs under `:elaborate` so the monad
dictionary can be inferred from the steps; an explicit
`(do DICT …)` needs neither `:type-check` nor `:elaborate`. Steps drawn
from two different monads report `Cannot apply …`. A `do` is desugared
at every depth — inside a `define` body, a lambda, or another `do` — by
the checker and elaborator, so a nested type-directed `do` is
elaborated exactly like a top-level one. A block with no statements, or
one that ends in `(NAME <- EXPR)`, is rejected. The bound actions need
not share a value type: a top-level dictionary such as `MaybeDict` is
generalized and every occurrence of the symbol is instantiated afresh,
so `(do MaybeDict (x <- (Just 1)) (y <- (Just "s")) (return y))` is
`(Just s)`.

**Lux-style monadic `let`.** Lux's monadic `let` puts the monad first and
the bindings after it, and termlisp reads the same shape:

```lisp
(let MaybeDict ((x (Just 1)) (y (Just 2)))
  (monad-return MaybeDict (+ x y)))     ; (Just 3)

(let ListDict ((x (Cons 1 (Cons 2 Nil))) (y (Cons 10 Nil)))
  (monad-return ListDict (+ x y)))      ; (Cons 11 (Cons 12 Nil))
```

The shape is unmistakable because the ordinary `let` has a binding list
where this one has a symbol. The bindings are **sequential**: each right
hand side is inside the continuations of the ones before it, so it can
use their names. A binding's left-hand side is a pattern, exactly as a
`lambda` parameter is; it destructures the value the action produced.
`_` discards a binding, and `BODY` is itself a computation in `MONAD` —
there is no implicit `monad-return`, so the body ends with one (or with
any other action) exactly as in Lux. The monad argument must be a symbol
naming a `MonadDict`; each binding is desugared to `conjoint (fmap
(lambda (PATTERN) REST) EXPR)` — Lux's `each`/`conjoint` decomposition
rather than a primitive bind — so it typechecks under `:type-check`,
`:elaborate`, or both.

```lisp
(let MaybeDict (((Pair a b) (Just (Pair 1 2))))
  (monad-return MaybeDict b))              ; (Just 2)
```

As with a `do` binding, the pattern matches the **unwrapped** value: the
continuation receives the `x` inside `(Just x)`, not the `(Just x)`
itself, so `(Just x)` is not a useful pattern in that position.

Lux's other monadic verbs take the dictionary explicitly; termlisp's
arguments are lazy, so an action argument is not run before the verb
chooses to run it:

| form | meaning |
|---|---|
| `(monad-then MONAD F)` | `\m. monad-conjoint MONAD (monad-fmap MONAD F m)` |
| `(monad-deferred MONAD A B)` | run `A`, then `B`, and keep `A`'s value |
| `(monad-if MONAD TEST THEN ELSE)` | bind `TEST`, then choose `THEN` or `ELSE` |
| `(monad-and MONAD A B)` | run both and return `(Pair a b)` |
| `(monad-when MONAD TEST ACTION)` | bind `TEST`; run `ACTION` only when it is `True`; return `Unit` |

```lisp
(monad-if MaybeDict (Just True) (Just 1) (Just 2))   ; (Just 1)
(monad-and MaybeDict (Just 1) (Just 2))              ; (Just (Pair 1 2))
(monad-and MaybeDict (Just 1) Nothing)               ; Nothing
(monad-when MaybeDict (Just True) (Just "ok"))       ; (Just Unit)
(monad-when MaybeDict Nothing (Just "ok"))           ; Nothing
```

`monad-deferred`, `monad-and` and `monad-when` each use the monad at two
different value types, so they are **syntax**, like `do` and the monadic
`let`; every other verb is an ordinary function. Their expansion repeats
the dictionary symbol at each use, and a dictionary defined at top level
is generalized, so each occurrence is instantiated on its own. The bound
actions therefore need not share a value type:

```lisp
(let MaybeDict ((x (Just 1)) (y (Just "s")))
  (monad-return MaybeDict y))                        ; (Just s)

(monad-and MaybeDict (Just 1) (Just "s"))            ; (Just (Pair 1 s))
(monad-deferred MaybeDict (Just 1) (Just "s"))       ; (Just 1)
(monad-when MaybeDict (Just True) (Just "s"))        ; (Just Unit)
```

This works because a dictionary value is now a syntactic value (a
constructor applied only to values) for the value restriction: building
the record runs nothing, so its type variables are generalized and each
use may instantiate them afresh. A dictionary held in a local binding
that did not generalize is still one value at one instantiation; define
it at top level, or bind it with a syntactic value, when one expression
needs it at two types.

**`quote` is the way to write code as data.** `'foo` is the symbol
`foo`, and `'(a b)` is the two-element list. That is the very data the
reader returns, so a quotation is the value a macro consumes and
produces; in checked code the checker gives a quotation a fresh type
variable, because code has no static type of its own:

```
'foo    => foo
'(a b)  => (a b)
```

`quasiquote` is the template form: `` `(a ,(+ 1 2)) `` answers
`(a 3)`, and `,@` splices a proper list into the surrounding one. Both
are ordinary expression syntax, not macro-only.

### Loading a `.tls` file

`termlisp-load` — the path `termlisp-load-prelude` and the library use —
reads a file with `termlisp-parse-file` and evaluates each top-level form
as **term-lisp**. There is no Emacs Lisp layer and no host reader
involved: `datatype`, `datatype-extension`, `define`, `rewrite`,
`reduce`, `do`, `class`, `instance`, `:`, a top-level `let` (plain or
monadic) and `provide`/`require` are all just forms of the language, so
nothing has to be re-spelled for a file.

```lisp
(datatype-extension Expr (Add Expr Expr))   ; a top-level form like any other
(let MaybeDict ((x (Just 1))) (monad-return MaybeDict (+ x 1)))
(provide "my-library")
```

The load is one batch and one transaction. A name a later form declares
is knowable while an earlier one is checked, forward references are
linked once the file has run, and coverage is flushed once at the end.
Success journals the file, with any feature `provide` stamped on the
record, so `remove` can undo the whole load and `require` can find it;
failure restores the environment and installs nothing. Loading only
reads the file: the magic string is an editor hint that the reader skips
as a comment, and nothing writes it back.

`termlisp-eval-file` runs a file the same way but does not journal it.
The `load` builtin uses the same path from inside a program, so a
library loads identically whichever route reaches it.

### Macros

A macro is term-lisp code that runs while a form is being read into the
program, not while the program runs. The code it consumes and produces
is the same data the reader returns — symbols, numbers, strings and
conses — so `Code` is not a second syntax tree: it is a quotation. A
macro is therefore an ordinary function from code to code.

There are two spellings:

```lisp
;; A pattern macro: parameters are patterns over syntax, and clauses
;; with the same name are tried in order.
(macro (unless 'True body) `Unit)
(macro (unless 'False body) body)
(macro (unless test body) `(if ,test Unit ,body))

;; A raw macro: the expression evaluates now to a function of one
;; argument, the list of argument forms.
(macro twice
  (lambda (args) `(Pair ,(code-head args) ,(code-head args))))
```

A pattern parameter is read like a `define` parameter:

| parameter | matches |
|---|---|
| `x` | any form; binds the syntax as `x` |
| `'LITERAL` | exactly that piece of code |
| `(Ctor p...)` | a form whose head is the symbol `Ctor` |
| `(:list x)` | the remaining argument forms, collected as a list |

The body returns one form, or `(splice FORM...)` to expand a top-level
call into several forms:

```lisp
(macro (define-two)
  (splice (code-list 'define (code-list 'one) 1)
          (code-list 'define (code-list 'two) 2)))
```

`quote`, `quasiquote`, `unquote` and `unquote-splicing` build forms;
`gensym` invents a fresh uninterned name for hygiene. When pattern
matching is not enough, `code-head`, `code-tail`, `code-cons`,
`code-list`, `code-length`, `code-append`, `code-reverse` and
`code-null?` manipulate a form as a list, while `symbol?`, `string?`,
`number?`, `symbol->string` and `string->symbol` inspect its atoms.
`macroexpand-1` and `macroexpand` show what an expansion produces.

Expansion happens before checking and evaluation, over a whole
submission or file in order. That gives the rules:

- A macro must be defined before the first form that uses it.
- A `macro` definition is consumed by expansion: it declares syntax and
  produces no value.
- An expansion may produce definitions that belong to the same batch,
  and a macro may expand into further macro calls.
- A macro body is not type-checked; it runs at expansion time. It may
  use the prelude, the builtins and anything an earlier load brought in.
  It **cannot** call a function defined later in the same batch, because
  the expansion pass runs before that batch's definitions are evaluated
  (building code with quasiquote needs no function at all).
- Expansion past `tl-expand-limit` levels is refused rather than looped
  on.

Macros live in the environment (`tl-env-macros`), so they are snapshotted
with a load and undone by `remove`, and a REPL submission registers them
for the next one.

The prelude's `when` and `unless` are the Lux shape: the arm not taken is
`Unit`, so a non-literal test makes both arms `Unit` in the `if` they
expand to, and the body has to be a `Unit` action too. A literal test is
decided at expansion instead, which is why `(when True 1)` answers `1`:

```lisp
(when True 1)    => 1
(when False 1)   => Unit
(unless False 1) => 1
(unless True 1)  => Unit
```

The prelude also carries the Idris2-flavoured syntax that can be built
from code alone. `let*` is the sequential `let ... in` spelling: each
binding's right-hand side sees the bindings before it, where an ordinary
`let` is parallel. The bindings are patterns, exactly as in `let`:

```lisp
(let* ((x 1) (y (+ x 1))) y)                  ; 2
(let* (((Just n) (Just 41)) (m (+ n 1))) m)   ; 42
```

`if-then-else` is Idris's `if ... then ... else` word order, expanding
to the prelude's two-clause `if`. The `assert` family is erased at run
time: `(assert e)` and `(assert_total e)` are `e`, and
`(assert_smaller smaller e)` is `e`. They are the places to say what a
termination checker would need to know; termlisp has no such checker,
so the hints change nothing and only document intent. `case`, which
cannot be a macro, is in the expression table above.

### Patterns

`tl-pattern-parse` (`termlisp-pattern.el:55`) turns a surface pattern into
a compiled one:

| surface | compiled | meaning |
|---|---|---|
| `_` | `(wild)` | match anything, bind nothing |
| `x` | `(var . x)` | bind `x` |
| `(:literal EXPR)` | `(lit EXPR)` | compare with the value of `EXPR` |
| `(:dot EXPR)` | `(dot EXPR)` | same value test, and say what it means |
| `(Ctor P...)` | `(con ...)` | destructure a constructor |
| `(:list NAME)` | `(rest . NAME)` | bind the remaining syntax elements of a macro |
| `(:rest NAME)` | `(list-rest . NAME)` | bind the remaining arguments as a `List` |
| `(:lambda NAME)` | `(lam . NAME)` | bind a function value |
| `(guard PAT EXPR)` | | `PAT` must match *and* `EXPR` must be `True` |
| `(or P...)` / `(and P...)` | | alternatives, or conjunction |

A bare symbol is a variable — unless it names a nullary constructor in
constructor position, in which case it is that constructor. Repeating a
variable inside one pattern is a *constraint*, not a shadow: both
occurrences must bind equal values.

A rest pattern must be the **last** pattern in its list; anything after
it signals `A rest pattern must be last`. A `guard` also needs its test
to reduce to the literal `True` — anything else counts as a failed match
rather than an error.

The two rest spellings are deliberately different. `(:list NAME)` binds
the remaining *syntax* elements as a host list, which is what macros such
as `let*` consume. `(:rest NAME)` is the runtime parameter: it binds the
remaining arguments as a termlisp `List`, and a dotted tail is its
shorthand. `(:list NAME)` therefore keeps its meaning inside a macro
even though both tags share one matcher.

```lisp
(define (car (Pair a b)) a)          ; destructuring
(define (is-zero (:literal 0)) True) ; value matching
(define (list (:list rest)) rest)    ; macro syntax, not runtime values
(define (collect . rest) rest)       ; runtime List of the arguments
(define (map a (:lambda fun)) (fun a)) ; passing a function
```

**Dot patterns** are the Idris2-style form, and they exist for the type
checker rather than for the evaluator. `lit` and `dot` run the identical
value check — evaluate the expression in the definition's scope and
compare it with the value on offer — but a literal is a constant the
checker *cannot enumerate*, whereas a dot is the programmer telling the
checker what stands at a position a constructor pattern could not name:

```lisp
(define (f (:dot (plus n m))) ...)  ; only when the argument is already
                                    ; `plus n m' reduced
(define (g (:dot k)) ...)          ; only when the argument is the value
                                    ; of `k' -- a bare `k' would bind it
```

The compiled tag is `dot`, but the surface spelling carries the colon,
like `:literal`, `:list`, `:rest` and `:lambda`. Writing
`(dot (plus n m))` makes `dot` a constructor name and fails with
`Unknown constructor in pattern: dot`.

At the value level it constrains nothing a literal would not. What it buys
is at the type level: `tl-clause--pattern-term` hands the checker the term
itself, so the codomain can reduce under it the way it reduces under a
constructor. Without the dot there is no way to say "assume this position
is that term" — the alternative is to bind it and hope.

### Types

Arrow types may be written infix or prefix; the parser splits on every `->`
in the type, so `(-> Int Bool)` and `(Int -> Bool)` are the same type, and
both are curried.

```lisp
(: not-void (Void -> Void))
(define (not-void v) v)            ; ¬⊥
```

Type application is `(List Int)` or `(Vec a n)`. Literals are legal in type
position — `Vec a 3` indexes by a number — as are type-level `lambda` and
an explicit `Pi`.

Type classes use dictionary passing:

```lisp
(class Functor (f) nil (fmap ((-> a b) -> (f a) -> (f b))))
(instance (Functor Maybe) FunctorMaybeDict)
;; (fmap (lambda (x) (+ x 1)) (Just 4)) => (Just 5)
```

The prelude declares `Functor`, `Applicative` (whose `lift-a2` composes
two effectful arguments with a binary function), `Monad` and `Foldable`,
whose `foldr` turns one structure's fold into the generic verbs
`to-list`, `length` and `fold-map`. `Monoid` and `Traversable` stay
dictionary-passing like the `monad-*` accessors — a `mempty` is a value
rather than a function, and `traverse` cannot be a class because a
method scheme may only apply its own class parameters. The dictionaries
ride in the prelude: `ApplicativeMaybeDict` and friends, `MonoidIntDict`,
`FoldableListDict`, `TraversableListDict`. The verbs that route through
a class method (`foldr`, `to-list`, `length`, `fold-map`, `lift-a2`,
`fmap`, `ap`, `pure`, `bind`, `return`) need `:elaborate t` or an
explicit dictionary; the Monoid and Traversable verbs take theirs
explicitly and work in either mode. `Ziplist` wraps a list as the
applicative that zips — `ap` pairs element by element and truncates at
the shortest side, and `pure` delivers one element, since eager lists
carry no `repeat` to stand for the lawful identity — and it carries
`Functor`, `Applicative`, `Foldable` and `Traversable` instances.  This
tower is the prelude's own termlisp implementation, not a binding to a
host monad library.

Types are propositions and programs are proofs, so the prelude carries the
constructive connectives:

| Proposition   | Type                              |
|---------------|-----------------------------------|
| truth `⊤`     | `Unit`                            |
| falsehood `⊥` | `Void` — declares no constructors |
| conjunction   | `(Pair a b)`                      |
| disjunction   | `(Either a b)` — `Left`, `Right`  |
| implication   | `a -> b`                          |
| negation `¬a` | `a -> Void`                       |

`absurd : ∀a. Void -> a` is `⊥`-elimination. `Void` has no constructors,
so there is no value to hand it. The checker does not stop you writing
`(absurd Void)`, though — a declared datatype name in term position *is*
a value, whose type is itself. Whether it runs is a runtime decision, not
a flag: it signals `absurd: Void has no values, so this call is
unreachable` with checking on or off (`test/prelude-test.el` asserts it
with both `:type-check` and `:elaborate` set).

### Kinds

Kinds are nodes too (`termlisp-kinds.el`), so kind unification reuses the
graph unifier. `*` is the kind of proper types, and an arrow kind is
written `(-> K1 K2)` — `->` is the head, right-associative — or
`(karr K1 K2)` cons-spelled. Two kinds go past that:

- `univ(T)` is the kind of the *values* of `T`. `Zero : Nat` because it is
  a `Nat`, and the universe leaf is what says which datatype a value came
  from. This is the level shift `DataKinds` needs and a plain `*` cannot say.
- `Π(x : k1). k2` binds a parameter so that `k2` may mention it: `(x : (univ a))`
  states that `x` comes out of `a`, which is the dependency `Eq` needs and
  three independent kind variables cannot say.

`tl-kind-parse` accepts exactly five shapes — `*`, a bare datatype name,
`(univ T)`, `(-> K1 K2)` and `(karr K1 K2)` — and nothing else. The arrow
is `->` in head position and right-associative, so `(-> * * *)` reads
`* -> (* -> *)`; `karr` is the same arrow cons-spelled. So a parameter
annotation can be written like this:

```lisp
(datatype (Vec (a : *) (n : Nat)) ...)     ; * and Nat
(datatype (T (a : (-> * *))) ...)          ; an arrow kind
(datatype (T (a : (karr * *))) ...)        ; the same arrow, cons-spelled
```

**`Π` is not one of them.** `(Π (x : *) *)` reports `Bad kind`, in either
spelling. The `Π` binders are *built* by the checker from the annotated
parameters of the declaration — you write the parameters, and the
dependent kind falls out. A datatype parameter's kind is therefore
written in the declaration's own scope:

```lisp
(datatype (Eq (a : *) (x : (univ a)) (y : (univ a))) (Refl : (Eq a x x)))
```

So `Int : *`, `List : * -> *`, `Vec : * -> Nat -> *`, `Fin : Nat -> *`, and

```text
Eq : Π(a : *). Π(x : univ(a)). Π(y : univ(a)). *
```

Every annotated parameter gets its own `Π` binder, so the arrow-looking
spelling `Π(a : *).  univ(a) -> univ(a) -> *` (which the commentary in
`termlisp-kinds.el` uses as prose) is **not** what the checker builds —
`test/curry-howard-test.el:173` asserts the form above. A lifted
constructor's argument kind is `univ` of its field's type: `Succ : Nat ->
Nat` as before, but `VCons : univ(a) -> univ((Vec a n)) -> Vec`.

That is what makes `Vec Int String` a kind error at the declaration instead
of a case somebody forgot to rule out.

```lisp
(: v (Vec Int String))            ; rejected: Kind error
(: v (Vec Int (Succ Zero)))
(define v (VCons 1 VNil))         ; => (VCons 1 VNil)

(define (vhd (VCons x xs)) x)     ; the index unifies with the scrutinee
(vhd (VCons 7 VNil))              ; => 7
(vhd VNil)                        ; rejected: its index is Zero
```

### System Fω

An arrow kind, a higher-kinded parameter, and a type-level `lambda` are
what lift the kind language past annotated `*` into a small Fω. Every
claim here is pinned by `test/curry-howard-test.el` and
`test/prelude-test.el`.

A datatype parameter may be annotated with an arrow kind, so it
abstracts over a *type constructor* rather than a type:

```lisp
(datatype (Box (f : (-> * *)) a) (MkBox (f a)))   ; Box : (* -> *) -> * -> *
(: b (Box Maybe Int))                             ; accepted
(: bad (Box Int Int))                             ; Kind error at the application
```

`Box Maybe Int` is accepted because `Maybe : * -> *` and `Box`'s first
parameter is annotated `(-> * *)`; `Box Int Int` is a kind error at the
declaration, not a case somebody forgot. A class parameter may carry the
same annotation — `(class Toy ((f : (-> * *))) nil (tof (-> (f Int) Int)))`
— and an instance is then checked against it: `(instance (Toy Int) ...)`
is refused because `Int : *` where a `(* -> *)` is required. A parameter
that is annotated but not written `(NAME : KIND)` is refused as
`Malformed parameter`. The prelude leaves its own parameters bare
(`(class Functor (f) ...)`) and lets the method signatures pin `f : * -> *`
by inference.

A type-level `lambda` is an ordinary `lambda` read in type position. Its
kind is inferred, so it meets an arrow-annotated parameter at an
application:

```lisp
(: b (Box (lambda (a) (Vec a Zero)) Int))   ; the lambda is (* -> *)
```

Application reduces through the same normalization the type level runs, so
a signature may compute its own index:

```lisp
(: v (Vec Int ((lambda (n) (Succ n)) Zero)))   ; reduces to (Vec Int (Succ Zero))
```

The reduction only fires while an environment is in reach. Ordinary
unification stays structural: `(Succ Zero)` and `((lambda (n) (Succ n))
Zero)` are two shapes until `tl-nbe-reduce-env` is bound, which is what
keeps unification predictable while still letting a signature reduce.

Finally, every type-level `rewrite` rule is gated at the kind level
before it is written. `tl-kind-preserve-check` normalizes both sides of a
rule at the kind level and refuses a reduct that lands at a different
kind. The whole rule set is bucketed `preserved` / `violated` /
`cannot-check` by the oracle test
`tl-kind-preserve-oracle-buckets-the-prelude-rules`, so a prelude change
that moves a rule between buckets fails the suite — the kind oracle is
one of the standing gates.

### Options

`termlisp-make-env` takes a plist merged over `termlisp-default-options`
(`termlisp-base.el:40`):

| option | default | effect |
|---|---|---|
| `:type-check` | `nil` | typecheck each top-level form before evaluating it; `datatype`/`datatype-extension` are skipped here but still parsed and kind-checked |
| `:elaborate` | `nil` | type-directed elaboration; inserts class dictionaries and handles `class`/`instance` |
| `:coverage` | unset | queue exhaustiveness questions, checked after a batch — see [Diagnostic knobs](#diagnostic-knobs) |
| `:occurs-check` | `nil` | occurs check during unification, in **both** checkers |
| `:fuel` | `100000` | evaluator fuel; exhaustion signals `fuel exhausted` |
| `:phase` | `B` | **unused — nothing reads it** |

`:type-check` and `:elaborate` are the two that change behaviour for
ordinary programs. `:elaborate` subsumes typechecking — when it is on, it
runs instead of the plain checker.

Two rows deserve more than the table gives them.

**`:occurs-check` is off by default, everywhere.** It is read by the plain
typechecker (`termlisp-types.el:2178`, `:2321`) as well as the elaborator
(`termlisp-elaborate.el:191`), so it is not something elaboration does —
it gates `Infinite type: %S unifies with %S` for whatever checker is
running. Turn it on when you suspect a type is looping back on itself;
leave it off when a program that should be fine is failing with that
message.

**`:phase` has no effect.** It appears in `termlisp-default-options` and
nowhere else — no code in the repository reads it. Rewrite rules do have
phases, but they are keywords (`:surface`, `:normalize`, `:desugar`, …)
and `tl-graph-rewrite` runs **all of them, in one fixed order**
(`termlisp-graph.el:333`, `:516`), narrowing the rule set by priority
within each phase rather than selecting one phase to apply. The `B` in
the default is inert. Treat the option as reserved and do not expect it
to select anything.

Numeric literals are inferred `Int` regardless of their runtime
representation, so `sin`/`cos`/`tan`/`exp`/`log`/`sqrt` are typed
`Int -> Int`, and so are the roundings `floor`/`ceiling`/`round`,
which answer a whole number in any case (inexact when the argument is
inexact). Rational and complex literals
are likewise `Int`: the static tower has no subtyping, and what the
checker needs for `1/2` is that it is a value rather than a call.

The run-time tower is R6RS-shaped. Its domains are exact integers
(Elisp bignums), exact rationals (`frac` conses), inexact reals
(Elisp doubles and Calc `float` conses) and complex numbers (`cplx`
conses); every value is a number, every real is complex, and the
standard predicates distinguish them by value rather than by
representation:

```lisp
(number? 1/2)        ; True
(rational? 1/2)      ; True
(integer? 4/2)       ; True
(exact? 1/2)         ; True
(inexact? 0.5)       ; True
(complex? 1)         ; True
```

`+`, `-`, `*`, `/`, `<`, `<=`, `>`, `>=`, `=`, `zero?`, `even?`,
`odd?`, `floor`, `ceiling`, `round`, `truncate`, `expt`/`^`, `quo` and
`mod` all dispatch through the tower. Exact division is exact:
`(/ 1 3)` is `1/3`, while `(/ 8 2)` keeps its native integer `4`.
Native integers and doubles stay on the fast path; only an operand on
the exact tower pays for Calc. The R6RS surface also includes
`complex?`, `real?`, `rational?`, `integer?`, `exact?`, `inexact?`,
`exact-integer?`, `nan?`, `infinite?`, `finite?`, `real-part`,
`imag-part`, `numerator`, `denominator`, `magnitude`, `angle`,
`make-rectangular`, `make-polar`, `exact`, `inexact`, `exact->inexact`,
`inexact->exact`, `quotient`, `remainder`, `modulo`, `number->string`
and `string->number`.

A numeric literal may carry an R6RS mantissa width, `x|p`, which asks
for the best binary approximation of `x` using a `p`-bit significand;
a nonempty width also makes the default representation inexact, while
`#e` keeps the rounded value exact.  A third argument to
`number->string` spells the width when printing an inexact number, and
follows the standard's minimum: the width is the least one at least as
large as the requested precision for which the string reads back as the
same number, and the digits are shortened when the width is below double
precision.  A subnormal prints its actual width even without a request,
so `(number->string 5e-324)` is `"5e-324|1"`, and a normal that happens
to use all 53 bits keeps no suffix.  For example:

```lisp
(string->number "1.5|3")        ; 1.5
(string->number "#e0.1|1")      ; 1/8
(number->string 0.1 10 5)       ; "0.1|52"
(number->string 0.75 10 2)      ; "0.8|2"
(number->string 0.5 10 5)       ; "0.5|5"
```

An inexact double switches to exponential notation when its leading
digit falls below the minus third or at the tenth power of the output
radix, as Chez does; the exponent is spelled in that radix, with no
plus sign, and a positional integral value keeps a trailing `.0`.
Radixes above ten stay positional, because `e` is a digit there.  A
bigfloat, whose exponent is unbounded, follows the same threshold: an
extreme value prints as `4.13e1455` instead of unfolding into hundreds
of digits, while an ordinary one keeps its exact positional spelling.

```lisp
(number->string 1e10)           ; "1e10"
(number->string 1e-4)           ; "1e-4"
(number->string 1024.0 2)       ; "1e1010"
```

The arithmetic, comparison and boolean operators are variadic in the
Lisp tradition, not just binary. `(+ 1 2 3 4)` is `10`, `(+)` is `0`,
`(*)` is `1`, `(- 10 1 2)` is `7`, `(/ 2)` is the reciprocal `1/2`,
`(< 1 2 3)` chains like Scheme's, and `(gcd 12 18 24)` and
`(lcm 4 6 8)` fold. `and`/`or` take any number of `Bool`s (and
short-circuit), `append`/`string-append` fold, and the identities are
Scheme's: `(and)` is `True`, `(or)` is `False`, `(gcd)` is `0`,
`(lcm)` is `1`. A two-operand call is exactly the curried definition
the prelude writes; a longer call is rewritten into nested two-operand
calls before checking and running, just as `list` is rewritten into
`Cons` applications below. A local binding shadows the operator, so a
lambda parameter named `+` keeps its own arity.

Variadic `list` has no fixed arity to express as a curried arrow, so it is
expanded to nested `Cons` applications in both the evaluator and the type
checker — the same trick Coalton uses for `make`/`make-list`. It therefore
acquires a type at each call site, and `Cons` enforces homogeneity:

```lisp
(list 1 2 3)         ; (List Int)
(list 1 True)        ; Cannot apply Cons to (Cons True Nil)
```

## Using the library

```elisp
(require 'termlisp)
```

API:

- `termlisp-make-env` — create an environment from a plist (see Options).
- `termlisp-parse` / `termlisp-parse-file` — read a string / file into a
  list of S-expressions.
- `termlisp-read-complete-p` — say whether a string reads to its end as a
  sequence of complete top-level forms.
- `termlisp-eval` / `termlisp-eval-file` / `termlisp-eval-form` — parse and
  evaluate a string / file / already-read form.
- `termlisp-eval-submission` — evaluate a string as one submission: forward
  names linked, the post-batch coverage check run, and the answer already
  rendered. This is what a REPL front end drives.
- `termlisp-typecheck` / `termlisp-typecheck-file` — typecheck without
  evaluating; returns the environment and signals on error.
- `termlisp-load` / `termlisp-load-prelude` — load a `.tls` file / the
  bundled prelude into an environment.
- `termlisp-value->string` — render a value.
- Builtins — the primitive functions term-lisp code can call: `eq`, `neq`,
  `+`, `-`, `*`, `/`, `quo`, `mod`, `cl-gcd`, `^`, `<`, `<=`, `>`, `>=`,
  `zero?`, `even?`, `odd?`, `absurd`, `factorial`, `floor`, `ceiling`,
  `round`, `sin`, `cos`, `tan`, `exp`, `log`, `sqrt`, `seq`, `first`,
  `rest`, `empty?`, `list`, `format`, `print`, `read-line`, `stdin`,
  `string-join`, `string-length`, `string-ref`, `substring`,
  `string->list`, `list->string`, `read-file`, `load`, `remove`,
  `provide`, `require`. `load`
  takes a file name — a relative one expands against the host's
  `default-directory` — and evaluates the file's forms into the running
  environment as one batch, answering `Unit`; the definitions it makes
  are visible to later forms and calls, the typechecker included. The
  load is a transaction: a file that fails partway is rolled back and
  installs nothing, and a load that finishes is journalled, so `remove`
  can undo it. `remove` takes the same kind of file name and restores
  everything the most recent load of that file changed — values,
  clauses, datatypes, types — so its names are unknown again; a file
  loaded inside another load comes out with that load rather than on
  its own.
- `provide` / `require` — library names, over the same journal machinery
  elisp's `features` list provides. A file that ends with
  `(provide "geometry")` stamps that feature onto the record of the
  load it ran inside; the per-environment journal of loads *is* the
  `features` list, so `remove` deletes a feature with the record that
  carried it and no separate unload step exists. `(require "geometry")`
  answers `Unit` immediately if the environment already holds the
  feature — idempotent, per environment — and otherwise appends `.tls`
  to the name and searches `termlisp-load-path` (nil means the host's
  `default-directory`, one directory per entry, no recursion) for the
  first readable candidate, loading it as the same transaction `load`
  runs. A file that loads without providing the feature is refused
  before anything is journalled, a feature two loads would claim is an
  error naming both files, a file requiring the feature it is being
  loaded for is refused rather than loaded forever, and `remove` and
  the REPL banner accept a feature name wherever they name a loaded
  library.
- Macro-time helpers — `splice`, `code-head`, `code-tail`, `code-cons`,
  `code-list`, `code-append`, `code-reverse`, `code-length`,
  `code-null?`, `symbol?`, `string?`, `number?`, `symbol->string`,
  `string->symbol`, `gensym`, `macroexpand` and `macroexpand-1`. These
  are the primitives a macro body uses; [Macros](#macros) is how they
  fit together.

The prelude defines the booleans, pairs, `Either`/`Void`, lists, `Nat`,
`Vec`, `Fin`, `Eq`, monads and type classes, the categorical tower —
`Monoid` (`mempty`, `mappend`, `mconcat`, the `Endo` monoid),
`Foldable` (`foldr`, `to-list`, `length`, `fold-map`), `Traversable`
(`traverse`, `mapm`, `sequence`, `sequence-a`), the reader's
`asks`/`local`, the ziplist datatype and its `Functor`, `Applicative`
and `Foldable` instances (`ziplist-pure`, `ziplist-ap`,
`ziplist-lift-a2`, `ziplist-fmap`, `ziplist-foldr`), its Traversable
walk (`ziplist-traverse`, `ziplist-mapm`, `ziplist-cons`,
`TraversableZiplistDict`), an insertion-ordered set library ported
from Kisaragi Hiu's ordered-set.el (`Set`, `set-from-list`,
`set-to-list`, `set-add`, `set-delete`, `set-contains?`,
`set-union`, `set-intersection`, `set-difference`,
`set-symmetric-difference`, `set-empty?`, `subset?`, `superset?`,
`disjoint?`, the empty set `set-nil`, and the set's `Foldable`
instance), together with the
operators
`=`, `xor`, `null?`, `map`, `list-member?`, `foldl`, `reverse` and `sort`, and an
arithmetic library: `abs`, `signum`, `min`, `max`, `positive?`,
`negative?`, `square`, `rem`, `div`, `gcd`, `lcm`, `sum` and `product`.

Example:

```elisp
(let ((env (termlisp-load-prelude (termlisp-make-env '(:elaborate t)))))
  (termlisp-value->string
   (termlisp-eval "(fmap (lambda (x) (+ x 1)) (Just 4))" env)))
;; => "(Just 5)"
```

## Debugging

### The REPL

`M-x termlisp-repl` opens a comint buffer with a `λ>` prompt. Input is
evaluated in the running Emacs, so definitions made at the prompt stay for
the rest of the session. The environment starts from
`termlisp-repl-options` (`:type-check` on by default), the prelude is
loaded into it unless `termlisp-repl-load-prelude` is nil, and every
file in `termlisp-repl-load-files` is loaded after the prelude. It
greets you with what the environment actually holds —
`Welcome to term-lisp (loaded: termlisp-prelude.tls, lib.tls).` for a
prelude plus one library, `(empty environment)` for neither — followed
by the options in force. A library that provided a feature is listed
by that name (`(loaded: termlisp-prelude.tls, geometry)`), one that
provided none by its file name.

The buffer is only the front end: whether an input may be sent is the
reader's answer (`termlisp-read-complete-p`), and evaluation goes through
`termlisp-eval-submission`, the driver the API list above documents —
`termlisp-repl.el` itself holds no interpreter wiring.

- `RET` sends the input when it reads as a sequence of complete top-level
  forms; an unfinished form moves to the next line and is indented, so a
  form can be typed across several lines without an escape character.
- `C-j` is `newline-and-indent` — a new line, without evaluating.
- `C-c C-t` toggles `:type-check` for the current environment and echoes
  `term-lisp :type-check on/off` in the echo area. The new value survives
  a restart.
- `C-c C-k` discards every definition, loads a fresh environment and
  prints `Fresh environment loaded.` Buffer, history, output and options
  are kept.
- `M-p`, `M-n`, `M-r` are comint's usual history bindings, and `C-c C-o`
  is `comint-delete-output` (delete the last result; `C-c M-o` clears the
  whole buffer).
- An input of `exit` (or `quit`) closes the REPL, after printing `Bye.`

Errors are printed in the buffer as `error: ...` and the REPL keeps
running, so the session survives a bad form. Five defcustoms shape it:
`termlisp-repl-buffer-name`, `termlisp-repl-prompt`,
`termlisp-repl-options`, `termlisp-repl-load-prelude` and
`termlisp-repl-load-files`. Every action is
also an `M-x` command (`termlisp-repl-return`, `-newline`, `-exit`,
`-restart`, `-toggle-type-check`), and `termlisp-repl` takes an optional
buffer name, so two live REPLs can be open at once.

Three things about the REPL's execution model are worth knowing before
you debug in it:

- **One submission is one batch.** Forward references are resolved across
  the whole submission, and `:coverage` is flushed *after every
  submission* — so a coverage complaint can appear one prompt later than
  the define that caused it.
- **A submission that fails partway is dropped.** Definitions that were
  already accepted stand; the rest of the queue is discarded.
- **Holes print without the `error:` prefix.** The REPL prints the goal
  lines themselves:

  ```
  λ> hole 1 : Int
  ```

### The error model

Most of what the package signals derives from `termlisp-error`, so a
caller can catch the whole family with one `condition-case`, or just the
phase it cares about:

```
error
 └─ termlisp-error                     base
     ├─ termlisp-parse-error           termlisp-reader
     ├─ termlisp-type-error            termlisp-types, termlisp-kinds,
     │                                 termlisp-ir-types, termlisp-exhaust,
     │                                 termlisp-io, termlisp-builtins,
     │                                 termlisp-base, termlisp-nbe
     ├─ termlisp-eval-error            termlisp-eval, termlisp-numeric,
     │                                 termlisp-graph, termlisp-builtins
     ├─ termlisp-abn-error             termlisp-abn
     ├─ termlisp-aldor-error           termlisp-aldor
     └─ termlisp-emit-error            termlisp-emit
```

The base `termlisp-error` is itself signalled directly, not only as a
parent — you will see it from the pattern and case machinery.

**Two things escape this family.** The first is the one you will hit
first: `termlisp-hole` is defined with no parent, so it derives from
`error` directly and a `(termlisp-error …)` handler will **not** catch
it. Catch it separately:

```elisp
(condition-case err
    (termlisp-eval "(+ 1 True)" env)
  (termlisp-error (message "%s" (cadr err)))
  (termlisp-hole  (message "unsolved goals: %S" (cadr err))))
```

The second is ordinary elisp's own `error` and `user-error`, raised from
a handful of places the language does not own: `Bad handle: %S`
(`termlisp-io.el:55`), `No applicable method (guard failed)`
(`termlisp-builtins.el:296`), the `Wrong number of arguments to %s` and
`No applicable overload of %s` that **emitted** code raises at runtime
(`termlisp-emit.el:188`, `:216`), and `Not in a term-lisp REPL buffer`
outside a REPL. A `(termlisp-error …)` handler misses all of those too.

Messages are signalled as `(signal 'SYM (list "…"))`, so the message of a
caught condition is its `cadr` — true for every `termlisp-*` error. Two
caveats, both of which cost real debugging time:

- **A hole's `cadr` is not a message.** `(signal 'termlisp-hole (list
  (tl-goal-lines tl-infer-holes)))` passes the goal lines *as* the single
  data element, so `cadr` is `("hole 1 : Int")` — a list of lines, with
  the string `Unsolved goal` coming from the symbol's `error-message`
  property, not from the data.
- **For anything not signalled by this package, `cadr` may not be a
  string at all.** `wrong-type-argument` carries a list of two. The REPL
  and `test/test-support.el` both fall back to `error-message-string`
  for that reason, and so should your handler.

### What the messages look like

Every message below was produced by running the form in the third column
— either live, or by the test suite that asserts it. They are the
messages you are most likely to meet first; they are **not** the whole
surface. This table has no `parse` row, and leaves out the Aldor, ABN,
emit and graph families, most of the builtin arity messages, and the
plain-elisp ones above — read it as a field guide to the common cases,
not a complete index.

The `phase` column is a label, not a handler selector: `kinds` and
`builtins` rows are `termlisp-type-error`, exactly like the `types`
rows, and the `eval` rows are `termlisp-eval-error`.

| phase | message | what you typed |
|---|---|---|
| types | `Cannot apply + to True` | `(+ 1 True)` |
| types | `Cannot apply Cons to (Cons True Nil)` | `(list 1 True)` — note the second half is the *argument expression*, not a type |
| types | `Cannot apply vhd to VNil` | `(define (vhd (VCons x xs)) x)` then `(vhd VNil)` |
| types | `Cannot apply absurd to 1` | `(absurd 1)` |
| types | `Unknown symbol: nosuch` | `(nosuch 1)` |
| types | `Unknown constructor in pattern: Nope` | `(define (f (Nope x)) x)` |
| types | `Guard expression is not Bool` | `(define (f (guard x 1)) x)` |
| types | `Clause of f does not match its signature` | `(: f (Nat -> Nat))` then `(define (f x) True)` |
| types | `Definition of g does not match its signature` | `(: g (Either Int String))` then `(define g (Just 1))` — the constant form; the function form gives `Clause of g …` |
| types | `inconsistent type` | two clauses of one function returning different types |
| types | `Malformed arrow type: (-> Int)` | an arrow with nothing to its right |
| types | `is not a proper type` | `(: r (Eq Int))` — tail of `Kind error: (Eq Int) is not a proper type; it has kind …` |
| types | `rewrite of f refused: the reduct is at Int, the pattern at Bool` | `(define (f True) True)` then `(rewrite (f True) 1)` — the gate before anything is written |
| types | `rewrite extends a function: (rewrite (NAME pattern...) body)` | `(rewrite f True)` — the shape needs an application |
| types | `rewrite of nope: no such function to extend` | `(rewrite (nope True) False)` — no clause list to extend |
| types | `reduce takes exactly one term` | `(reduce a b)` — an unchecked environment reports the same text as `termlisp-eval-error` |
| kinds | `Kind error: Vec argument 2 is a * where a Nat is required` | `(: v (Vec Int String))` |
| kinds | `Bad kind: ...` | a malformed kind annotation |
| eval | `fuel exhausted` | a looping rewrite, or `:fuel` set too low |
| eval | `TGR fuel exhausted` | `(reduce (spin Zero))` with `:fuel 30` — the graph rewriter's step budget |
| eval | `Cannot extend non-open datatype Bool` | `(datatype-extension Bool (Meh))` |
| eval | `Division by zero` | `(/ 1 0)` |
| eval | `do requires at least one statement` | `(do)` |
| eval | `do cannot end with a binding` | `(do (x <- (Just 1)))` |
| eval | `<<loop>> detected while forcing a thunk` | a thunk that forces itself |
| builtins | `+ expects 2 arguments, got 3` | wrong arity on a primitive — `termlisp-type-error`, raised at *runtime* |

Some messages carry more than one line. A signature mismatch prints the
two types it could not reconcile:

```
Clause of f does not match its signature
  the signature says: (-> Nat Nat)
  this clause gives:  (-> Nat Bool)
```

Coverage messages name the case that is missing, which is the useful
part. Each is prefixed with the function name and they join with `"; "`
into a **single** `termlisp-type-error`:

```
f: match is not exhaustive; no case for (Succ _)
g: clause 3 is unreachable
f: coverage undecidable here (the checker could not enumerate this type)
```

If the coverage checker runs out of budget it says so rather than lying:
`Coverage: fuel exhausted after 10 steps`, with the budget in
`tl-exh-fuel` (a global, default 8192 — not an option).

Kind *rendering* uses the same spellings as the source: `univ(a)`,
`(k1 -> k2)`, and `Π(x : k). k` for a binder, with **one** space after
the period. `Eq` prints as
`Π(a : *). Π(x : univ(a)). Π(y : univ(a)). *` — matching the kind the
declaration actually builds, not the arrow form used in prose.

### Diagnostic knobs

- `:type-check` / `:elaborate` — turn the checker on. Most wrong programs
  fail here rather than at runtime, and this is the first thing to reach for.
- `:coverage` — checks exhaustiveness *after* a batch of definitions,
  because a function's clauses may be spread over several `define` forms.
  The bundled `if` is written that way, and checking after each clause
  would report a half-written function as incomplete. Four things gate
  it, and missing any one of them gives you silence rather than a report:
  the checker must be on (the questions are announced from inside
  `tl-typecheck-define`), `termlisp-exhaust` must be loaded (its post-batch
  hook is a `setq`, a single global slot, not `add-hook`), and
  **something must call `tl-run-post-batch`** — `termlisp-eval-submission`,
  `termlisp-load` and `termlisp-typecheck-def` do; `termlisp-repl` and the
  test suites reach it through the first of these rather than calling the
  hook themselves, while `termlisp-eval` does not call it at all, so a plain
  caller with `:coverage t` waits forever for a check that never comes.
- `:fuel` (default `100000`) — bounds evaluation. Exhaustion is
  `fuel exhausted`, which usually means a rewrite rule loops rather than
  that the number is too small.
- `tl-exh-fuel` (default `8192`) — the same backstop for the coverage
  checker. It is a global, not an option.
- `tl-coverage-announcements` — the queue of definitions waiting to be
  checked. `termlisp-load-prelude` binds it to nil, so the bundled library's
  deliberate partial functions are never reported.
- `:occurs-check` — gates `Infinite type: %S unifies with %S`. Off by
  default, in both checkers.
- `tl-type-lenient` / `tl-type-lenient-clauses` — an oracle mode that
  *suppresses* clause-mismatch errors instead of raising them, for
  running a known-questionable definition through the checker.

There is no stepper or trace for the evaluator or the rewriter. The
diagnostics are the type checker, the coverage checker, and fuel.

### Holes

`_` in expression position is a hole, and it is the most useful debugging
tool the language has — but only while the checker is running. Without
`:type-check` or `:elaborate`, `_` is just an unknown symbol:
`(+ 1 _)` reports `+ expects numbers, got _` rather than leaving anything
to inspect. With the checker on, a hole types as a fresh variable, and the
context still constrains it, so asking for the goal tells you what the
compiler already decided:

```lisp
(+ 1 _)      ; leaves a hole the context has decided is a number
```

What comes back is exactly that decision. In the REPL, printed bare:

```
λ> hole 1 : Int
```

The same condition, rendered by `error-message-string` or by the test
harness, looks different — the `Unsolved goal` prefix comes from the
symbol's `error-message` property, and the goal lines are the entire
`cadr`:

```
Unsolved goal: ("hole 1 : Int")
```

A form left with holes is not something to run: there is no value to
produce. It signals `termlisp-hole` before the evaluator sees it, whatever
the options, and a batch caller catches it as described above — one
display line per hole in the `cadr`.

### Inspecting values and types

- `termlisp-value->string` renders a runtime value, forcing thunks.
- `termlisp-typecheck` returns the environment, so after a successful call
  the inferred scheme is in `tl-env-type-env`.
- `tl-type-to-datum` turns a type node into a plain datum you can `equal`
  against. Its `?N` variable numbering follows traversal order, which is an
  implementation detail; the test suite renames them to `%1`, `%2`, … in
  first-appearance order before asserting, which is the stable spelling.

Note that the two printers disagree, deliberately. The same list renders
as `(Cons Zero (Cons (Succ Zero) Nil))` from `termlisp-value->string` and
as `[Zero,(Succ Zero)]` from `(format "~a" …)` — the first is elisp-shaped
and shows the runtime representation, the second is Aldor-shaped and
shows the language's own view of a list. That `format` is the **termlisp**
builtin, not elisp's: it takes exactly two arguments and accepts `"~a"`
as its only format string (`termlisp-io.el:280`).

Callable values are the one place where the printers agree. Both name
the shape and stop: a closure is `#<closure>`, a pending application
`#<partial>`, a multi-clause function `#<function>`, a first-class
primitive `#<primitive +>`, and a macro splice `#<splice>`. Neither
printer walks into the body, the environment or the argument thunks,
and `print` writes the same form. Printing a procedure structurally
would expose the whole lexical environment, which is a host object and
not the value. Error messages spell a value through the same alist
(`tl-value->message`), so a wrong-type error reads `got #<closure>`
rather than the struct.

`eq` follows the same boundary. Data compares structurally, down to its
leaves; a procedure compares by identity, so two distinct closures are
not equal even when their bodies look alike, while a bound closure is
equal to itself. A first-class primitive is a singleton, so `(eq + +)`
holds and `(eq + -)` does not. This keeps equality from reading a
closure's body and lexical environment, which is the same host object
printing refuses to expose.

### A working order

Given a program that does not do what you want:

1. Turn `:type-check` on if it is off. A surprising share of "wrong answer"
   reports are ill-typed programs that were allowed to run.
2. Turn `:coverage` on if the program pattern-matches — together with the
   checker, which is what announces the definitions. An unaccounted case
   is named in full, e.g.
   `f: match is not exhaustive; no case for PEnd`.
3. Put a `_` where you are unsure and read the goal.
4. If it typechecks and still misbehaves, check whether a rewrite loops —
   `fuel exhausted` or `<<loop>> detected` are the signatures of that.
5. Re-run the same form in a fresh environment (`C-c C-k` in the REPL). A
   definition leaking in from an earlier experiment is a common cause.

### Writing a minimal repro

The test suite's own macros are the shortest path to one, and they show the
shape a report should take (`test/test-support.el`):

```elisp
(tl-test-eval tl-some-name "(fmap (lambda (x) (+ x 1)) (Just 4))" "(Just 5)"
              '(:elaborate t))
(tl-test-reject tl-other-name "(list 1 True)" "Cannot apply"
                '(:type-check t :elaborate t))
(tl-test-covers tl-third-name "(define (f (Zero)) True)"
                '(:type-check t :elaborate t :coverage t))
```

Each of the three builds a **fresh** prelude environment from the given
options, so nothing leaks between cases. That isolation is exactly what
makes a minimal repro minimal: if you can name the option plist and the
form, you have a report.

Two of those signatures are worth copying exactly:

- The coverage macro needs the checker **as well as** `:coverage`.
  `'(:coverage t)` alone is silent — coverage questions are announced
  from inside `tl-typecheck-define`, so without a checker the macro
  receives nothing and the test *passes on a non-exhaustive function*.
  Every coverage test in the suite passes `:type-check t :elaborate t`.
- `tl-test-type` is the one macro that does **not** build an
  environment: it renders a type straight through the reader and the
  printer, which is why it cannot be used for a program-level repro.

## Extending termlisp from Emacs Lisp

### A builtin and its type

Adding a primitive takes two registrations, and they have to agree.

```elisp
(tl-register-builtin '+
  (lambda (args) (tl-check-numbers args '+) (+ (nth 0 args) (nth 1 args))))
```

`tl-register-builtin (name fn)` puts `fn` in `tl-builtins`. `fn` receives
the argument list with every argument already forced to weak head normal
form by the driver. Raise `termlisp-type-error` for bad input, using one of
the helpers — `tl-check-one-arg`, `tl-check-one-number`, `tl-check-numbers`:

```elisp
(tl-check-numbers args '+)
;; "+ expects 2 arguments, got 3"
;; "+ expects numbers, got True"
```

The type is a separate registration, and without it the typechecker knows
nothing about the builtin:

```elisp
(let ((a (tl-fresh-tvar)))
  (tl-register-builtin-type
   'eq (tl-tscheme (list a) (tl-tarrow a (tl-tarrow a (tl-tbool))))))
```

`tl-register-builtin-type (name scheme)` puts `scheme` in
`tl-builtin-types`. Two steps is deliberate: the runtime table and the type
table are read by different layers, and keeping them separate lets a host
override one without the other.

### What a primitive answers

A primitive answers data: an Int, a Character code, a String, a symbol, or
a structure built from them. It never answers a function. Functions are
values the surface language builds — a closure carries parameter
patterns, a body and a term environment — so constructing one in elisp
would put semantics somewhere the reader and the typechecker cannot see.
When a primitive has to yield a function, the prelude wraps it in
term-lisp:

```lisp
(define (io-read-file path) (lambda (w) (Pair (read-file path) w)))
```

`read-file` is the primitive and answers a String; the lambda is written
where the language can see it. `tl-call-builtin` enforces the data half
of the rule at every primitive call: a host function in the answer is
reported by the primitive's name there, instead of surfacing later as
`Not a function` with its captured environment printed. Values the
language made — a closure passed through `seq`, a first-class builtin —
are ordinary data and pass untouched. The test suite pins both the check
and the absence of closure construction in the primitive libraries.

### Rewrite rules

Two constructors, both building a `tl-grule`:

```elisp
(tl-make-grule NAME PHASE PRIORITY PATTERN TEMPLATE &optional GUARD CLAUSES)
(tl-make-crule NAME PHASE PRIORITY CLAUSES &optional GUARD)
```

- A **pattern/template** rule matches `PATTERN` and rebuilds the node from
  `TEMPLATE`.
- A **clause-based** rule takes `CLAUSES` as `(PATTERN . TEMPLATE)` pairs,
  whose patterns come from `tl-pat-parse` in `termlisp-case`. The clauses
  are compiled into a decision tree once and dispatched through it, so
  variadic rules can be written with list patterns and `(prest NAME)`.

`PHASE` selects which rules apply — `tl-graph--rules-for` filters by phase
— and `PRIORITY` orders those that do, ascending. An optional `GUARD`
further constrains a rule.

Two top-level forms speak this machinery. `(reduce TERM)` reads a term
as a term — it does not evaluate — and unfolds it under the
environment's rules, with `:fuel` as its budget; the reduct it hands
back is a term again, ready to splice into a program or to read as
data. `(rewrite (NAME PATTERN...) BODY)` goes the other way: it adds a
clause to an existing function, and the clause is admitted only when
the rule the pair makes passes its three gates — `tl-preserve-check`
must find it preserving the types of the terms it rewrites,
`tl-kind-preserve-check` the kinds of the types the type layer could
unfold it inside, and a trial through `tl-dpo-normalize` must leave
`tl-dpo-last-gluing` nil, every cut the rule takes at its own pattern
having been local. A value can be re-generalized after a cut that
reaches outside the redex, which is why `reduce` records that verdict
and carries on; a kind cannot, so `rewrite` refuses it. Every refusal
signals `termlisp-type-error` before the clause list is touched, so a
refused `rewrite` leaves the environment exactly as it was.

### Hooking reduction

`tl-graph-whnf` (`termlisp-graph.el:60`) is a `defvar` holding a function
of one node returning its weak head normal form, or nil. A host that
reduces *while it matches* binds it. The type layer cannot tell that
`plus Zero n` is a `Succ` without reducing it first, so a clause guard or a
literal comparison cannot decide without the host's normaliser:

```elisp
(let ((tl-graph-whnf (lambda (arg) (tl-nbe-whnf arg nbe))))
  ...)
```

That binding is exactly how `termlisp-nbe.el` plugs its normaliser into
`termlisp-case` and into the rewriter.

`tl-graph-step-hook` (`termlisp-graph.el:68`) is the observation point
for the walk rather than for one node. It is called as
`(HOOK GRAPH NODE RULE REDUCT)` after a rule has reduced `NODE` to
`REDUCT` and before `REDUCT` is recorded in `NODE`'s memo slot, so the
graph the hook sees is still the graph the step is about to take.
`tl-dpo-normalize` (`termlisp-dpo.el:416`) binds it to ask, at every
step, whether the cut that step is about to take is local; the first
verdict that is not is written to `tl-dpo-last-gluing`
(`termlisp-dpo.el:408`) — `(dangling NODE)` for a redex a holder
outside the match still reached, nil when every cut was local.

### The environment

`tl-env` is a plain struct whose slots a caller can read and write:

| slot | holds |
|---|---|
| `functions`, `clauses` | defined functions and their clause lists |
| `datatypes`, `constructors` | datatype declarations and their constructors |
| `type-env`, `sig-env`, `kind-env` | inferred schemes, declared signatures, kinds |
| `class-env`, `instance-env`, `method-env` | type classes and their dictionaries |
| `macros` | user macros, as `tl-macro` objects |
| `globals` | global bindings |
| `options` | the option plist |
| `current` | a linked environment, if any |

`tl-env-option (env key &optional default)` is the accessor to use rather
than reading the plist directly.

### Batch hooks

Coverage runs later than typechecking, and does not want the typechecker to
depend on it. Two globals bridge the gap:

- `tl-coverage-announcements` — each `(ENV NAME TYPE)` pushed as a `define`
  finishes typechecking.
- `tl-post-batch-hook` — called once with the accumulated list; this is
  where the coverage layer is reached.
- `tl-run-post-batch` — runs the hook over the queue and clears it, so an
  error in the hook cannot leave a stale definition queued for the next
  batch.

## Metaprogramming

### Reading, building, evaluating

The public API is enough to write a termlisp front end of your own. The
full loop — generate source from elisp, parse it, walk it, evaluate it,
inspect the result:

```elisp
(require 'termlisp)

(defun my/tl-inc-n (name n)
  "Return termlisp source defining NAME as N nested increments of x."
  (let ((body 'x))
    (dotimes (_ n) (setq body (list '+ body 1)))
    (format "(define (%s x) %s)" name body)))

(let* ((env (termlisp-load-prelude (termlisp-make-env '(:type-check t))))
       ;; 1. Generate source.  This is ordinary elisp string building.
       (src (mapconcat (lambda (n) (my/tl-inc-n (format "inc%d" n) n))
                       '(1 2 3) " "))
       ;; 2. Parse.  `forms' is a list of ordinary elisp data, so walk,
       ;;    rewrite, or build it with any tool you like.
       (forms (termlisp-parse src)))
  ;; 3. Evaluate each form in order; `termlisp-eval-form' takes one
  ;;    already-read form, so the driver is yours.
  (dolist (f forms) (termlisp-eval-form f env))
  ;; 4. Evaluate an application that was never written as source.
  (termlisp-value->string (termlisp-eval-form '(inc3 0) env)))
;; => "3"
```

`termlisp-parse` returns plain S-expressions, so source generation needs
nothing special — `format` is usually enough, and `list`/`cons` work when
you would rather build the forms than the text. Note that
`termlisp-eval-form` handles exactly one form: it does not walk the list
for you, which is what makes it usable as a building block. The `.tls`
prelude is loaded this way.

`tl-graph-build (sexp)` builds a term graph directly from an S-expression,
sharing structurally identical subterms. Heads listed in
`tl-graph-opaque-heads` (currently `quote` and `function`) become a single
opaque leaf holding the whole subterm, so deep quoted data is neither
traversed nor rebuilt.

### Emitting Emacs Lisp

`tl-emit-program (forms)` compiles termlisp top-level forms to a list of
Emacs Lisp forms. The output is standalone: functions become `defun`s,
values `defconst`s, `if` becomes the elisp special form (both branches
lazy, matching Aldor's conditional), and constructor applications become
tagged lists with booleans mapped to `t`/`nil`.

Supported includes single-clause defines, lambdas, `if`, `and`/`or`/`not`,
arithmetic and comparison, constructor applications and nullary
constructor references, the list operations `first`/`rest`/`empty?`
inlined to `car`/`cdr`-style accesses, records and unions (which become
plain vectors), arrays (vectors), and the statement forms produced by loop
lowering — `Seq`→`progn`, `Let`→`let*`, `While`→`while`, `Catch`, `Break`
and `Iterate` throwing to the fixed tags `tl-loop-break` and
`tl-loop-next`.

Self tail calls are optimized: a `defun` whose body calls itself in tail
position is rewritten as a loop that rebinds its parameters from an
argument vector, so tail recursion runs in constant stack.

`tl-emit-program` has no pattern-matching equivalent, so it **refuses
pattern parameters outright** rather than emitting something that merely
resembles elisp:

| source | result |
|---|---|
| one clause, pattern params | `termlisp-emit-error`: `Pattern parameters not yet supported in f` |
| several clauses, plain params, differing arities | emits — arity dispatch via `pcase` |
| several clauses, plain params, one arity | emits — dispatch on the lowering's `%guard` tests |
| any clause with pattern params, in an overload | `termlisp-emit-error`, same message |

The check covers the definition as a whole: one patterned clause
rejects the overload it belongs to. So

```lisp
(define (f (Cons x xs)) 1)
(define (f Nil) 2)
```

reports `Pattern parameters not yet supported in f` **at emit time**.

It did not always. The single-clause path always checked; the overload
path did not, and `tl-emit--var-name` renames only `t` — so a pattern
was emitted straight into the arglist as

```elisp
(apply (lambda ((Cons x xs)) 1) tl-args)
```

which parses as valid elisp and fails when the function is *called*,
with nothing downstream reporting that the emit went wrong. That is the
class of failure to suspect if emitted Aldor code blows up in elisp
rather than in the emitter.

### The Aldor front end

The reference pipeline is

```
.as --aldor -Fabn--> .abn --tl-abn-read-file--> ABN tree
    --tl-aldor-lower--> termlisp IR --tl-emit-program--> Lisp forms
```

and the in-process path, selected with `:parser 'builtin`, is

```
.as --prep--> --lex--> --layout--> --parse--> tree
    --tl-aldor-scope-annotate--> ABN --tl-aldor-lower--> IR --> Lisp
```

A built-in front end now covers the text, lexical and grammatical stages
that precede `aldor -Fap` output.  `termlisp-aldor-prep.el` mirrors the
includer: it expands `#include`, `#reinclude` and `#includeDir`, selects
`#if`/`#elseif`/`#else` branches from `#assert` properties, applies
`#line`, and keeps a per-line file and line origin for diagnostics.  It
also applies the directives the reference handles after scanning: an
active `#error` is fatal, `#quit` stops preprocessing, and
`#library`/`#libraryDir` are validated and recorded (their archives are
not loaded, which this front end does not need for source-defined names).
`termlisp-aldor-lexer.el` scans positioned tokens, turns
`++`/`+++` lines into post- and pre-document tokens, and
`termlisp-aldor-linear.el` replaces the indentation of `#pile` sections
with the same `#settab`/`#backset`/`#backtab` markers as `linear.c`.
Documentation lines count as non-blank but not as ordinary code, so
they take part in layout without forcing a `#backset`; the grammar then
consumes them into `Documented`/`DocText` nodes, which normalisation
erases into comment metadata like `abnDocumented` does, leaving the
`-Fap` shape unchanged.  `termlisp-aldor-parse.el` builds that same
unannotated tree
(accessible as an s-expression through `tl-aldor-parse-sexpr`) and
applies the compiler's normalisations directly — a definition becomes a
`Declare` plus nested labelled `Lambda`s, a domain-valued body wraps its
type in `(With TYPE ())`, an `Exit` below a non-sequence node is
wrapped in a singleton `Sequence`, and a `Qualify` of an application
moves onto its head.  Prefix operators (`is(T)`, `-$R(x)`) and bare
qualified operators (`<$T`) are distinguished by whether an operand
follows.  Every file in `aldor/lib/aldor/src` parses, and 1160 of the
1190 files under `aldor/lib` do; the thirty that do not are the scanner
and layout error fixtures that the reference compiler also rejects, plus
the `debuglib` sources whose active `#else` branch reaches `#error`
under the default options.

The lowering also reads syme types, which `-Fap` does not carry.  The
`builtin` path expands macros with `termlisp-aldor-macro.el` and runs
`termlisp-aldor-scope.el` between parsing and lowering.  Expansion
follows `macex.c`: `macro`/`MDefine`/`MLambda` definitions are removed,
`==>` definitions (including the curried form) are normalised by
beheading the left-hand side, parameters are alpha-converted, and uses
are substituted in source order, including macros from included files.
The scope pass then splices the declarations the source actually writes
(parameters, locals, top-level definitions and type aliases) into each
`Id`, and records the expression types the lowering reads: a `+->`
lambda, the result of an application whose head has an arrow type, and
a bracket value whose binding declares a `Record` or `Union`.
Together these cover the five lowering sites inventoried under B1 in
`TODO.md`.  It also reconstructs the reference ABN's `exporter` and
`original` syme links, resolves `import from`, qualified `D.op`/`op$D`
selections and parameterized domain instantiations, and instantiates
and matches member schemes with structural unification and an occurs
check.  `import` declarations are visible throughout their block while
block-local declarations still shadow imported members, and the FriCAS
library-name and `Integer` operation tables reproduce the reference
`#include "fricas"` prelude, including `Enumeration(x)`'s implicit type
parameter.  Names exported from installed libraries come from the
`.asy` export summaries read by `termlisp-aldor-asy.el`, so a domain's
exported names and types resolve without loading `.ao` archive bodies.
A name that cannot be resolved is recorded with its source position and
an application whose head has no recoverable type is refused by name
and position rather than guessed or silently interned; constructs
outside the supported subset are likewise refused.  With `:fallback t`,
the reference `-Fabn` compiler then runs and
`tl-aldor--last-fallback-reason` records why.  The oracle test compares
the built-in and reference lowerings on fixtures with and without
macros, and on fixtures with category defaults, `extend`, direct and
qualified domain selections, aggregate brackets, block-level imports
and an `#include "fricas"` header; `TODO.md` records the remaining
`.ao` body work.

#### Limits and explicit refusals

The built-in path refuses what it cannot lower instead of guessing.  A
refusal signals `termlisp-aldor-error` (or `termlisp-parse-error` during
macro expansion) and names the construct and its source position when
one is available.  The concrete cases are:

- **Archive bodies and macros.**  Neither path loads `#library` `.ao`
  archive bodies.  The built-in path reads installed `.asy` export
  summaries for imported names and types and expands macros written in
  the source or its includes, but it cannot execute an archive function
  body or expand a macro that exists only in an `.ao`.
- **Unresolved names and unrecoverable calls.**  Every name the scope
  pass cannot resolve, whether in an expression or a type, is recorded
  with its source position and never interned.  An application whose
  head is an identifier with no recoverable syme type is refused as
  `Application of |NAME| at FILE:LINE:COL needs an inferred syme type`.
  Scope inference is declaration-driven -- written `Declare` and arrow
  types, local aliases, lambdas, applications, projections and
  aggregate/bracket expectations -- not a general inference of every
  expression shape.  With `:fallback t`, the reference compiler is then
  tried and `tl-aldor--last-fallback-reason` records this reason.
- **ABN nodes without a lowering.**  A `Quote` node is refused as
  `Unsupported ABN node |Quote|` (the parser never constructs it; only
  a legacy `.abn` file can contain it), as is any other ABN tag the
  lowerer does not handle.
- **Assignment targets.**  Statement assignment supports a variable, a
  `Record`/`Union` field (`r.f := v`), an array or string element
  (`a(i) := v` when the receiver type supplies the array or `set!`
  operation), and tuple assignment `(a, b) := ...` whose targets are
  simple variables.  Other left-hand sides are refused as
  `Unsupported assignment target`.  In expression position the receiver
  of a field or element write must be a real variable (a parameter or a
  loop-promoted local), not a substitution-bound local; otherwise
  `Expression assignment to non-variable` is signalled.
- **Statements, `where` and locals.**  A non-final sequence element
  must be a supported local, import, define, assignment, `Repeat`,
  `Exit`, `Return`, nested `Sequence` or handled control/effectful form
  (`If`, `Break`, `Iterate`, `Apply`, `Yield`, `Generate`, `Where`,
  `Assert`, `Goto`); any other non-final element is refused as
  `Unsupported sequence element |TAG|`.  A `where` block accepts
  `Define` items (ordinary definitions or compile-time type aliases);
  other items are refused as `Unsupported where element |TAG|`.
  `local` must be a declaration (`local x: T;`) or an initialized
  declaration (`local x: T := e;`).
- **Loops and generators.**  Iterators are `while`, `for ... in` and
  `repeat` (including lockstep multiple iterators and `|` filters).
  The target of a `for` or `collect` must be one variable name;
  destructuring targets are refused as `unsupported for-loop target`
  (or `collect without a variable`), and an iterator kind other than
  `while` or `for` is refused as `Unsupported loop iterator |TAG|`.
  `collect` requires a `for` generator.  `yield` is legal only inside a
  generator and `break`/`iterate` only inside a loop.
- **Unions and cases.**  Union construction (`union v`, bracket
  construction) and `case` require a resolved `Union` type and branch
  tag.  Missing or ambiguous branches are refused
  (`union without an identifiable branch`, `union branch not in type`,
  `No union branch |TAG|`, `union bracket without an identifiable
  branch`), and `case` off a union is refused as `case is only
  supported on unions`.
- **Parameters and macros.**  A function or lambda parameter must lower
  to an identifier (an `Id` or a `Declare` around one); a parameter
  shape with no name is refused as `Unsupported parameter`.  Local
  macro usage is also bounded: a macro that expands to itself and a
  macro call with the wrong argument count are refused as
  `termlisp-parse-error` at the use-site position.

On `dev`, `make corpus` runs both corpus-wide checks in one command.
It compares `tl-aldor-parse-sexpr` with `aldor -Fap` for all 88 files
under `aldor/lib/aldor/src` and reports the first difference with its
file, position and subterms.  The same run then parses, expands
macros, annotates scopes, lowers, emits and byte-compiles every file in
process; a refusal is reported with its stage and position and the run
continues.  All 88 files currently parse to the reference tree, and all
88 lower, emit and byte-compile in process against the installed `.asy`
exports, so a parse difference is the only condition that fails this
target.

The same run also lowers the reference `aldor -Fabn` ABN of every file
and compares it with the built-in lowering.  Fresh generator
temporaries are renamed before the comparison because their numeric
suffixes record allocation order, not meaning.  Lowering matches on 83
of the 88 files with 0 differences; the other five fail in the
reference compiler before a reference lowering exists.  Those failures
are `aldor_gloopd.as` (the reference rejects the `extend List(T)' `<<'
declaration because `T' lacks `OutputType` or `PrimitiveType'),
`base/sal_iterable.as` and `base/sal_syntax.as` (the reference
`aldor.as' fails with `No meaning for identifier Boolean', and
`sal_syntax.as' then faults), and `lisp/sal_sexpr.as` and
`util/sal_fname.as` (the reference `aldorio.as' fails on `File' and
`WriterManipulator').  The report prints the stage and the known cause
for each of these files, and a new difference is never silently
accepted.  Set `TERMLISP_ALDOR_CORPUS` to point the harness at another
source tree.

#### Using the parse front end

The stages are usable one at a time:

```elisp
;; Positioned tokens, including the final `eof' token.
(tl-aldor-tokenize "x: Integer == 1;" "<stdin>")

;; Preprocess (includes, asserts, `#line'), lex, lay out and parse a file.
(tl-aldor-parse-file "/path/to/file.as"
                     (list (tl-aldor-fricas-algebra-dir)))

;; Parse a string; the tree carries positions and annotations.
(tl-aldor-parse-string "#pile\nf(): Integer == 1\n" "<stdin>")

;; The same tree in the unannotated `aldor -Fap' s-expression shape.
(tl-aldor-parse-sexpr
 (tl-aldor-parse-string "x: Integer == 1;" "<stdin>"))

;; Recover after several errors instead of stopping at the first.
(let ((result (tl-aldor-parse-errors "x: Integer == ;\ny: == 1;" "<stdin>")))
  (list (tl-aldor-parse-sexpr (nth 0 result))   ; items that parsed
        (nth 1 result)))                        ; FILE:LINE:COL messages
```

`tl-aldor-parse-string` signals `termlisp-parse-error` at the first
error; `tl-aldor-parse-errors` returns `(TREE ERRORS)` and keeps the
top-level items that did parse.  Recovery tracks parentheses, brackets,
braces and `#settab`, so a later top-level item is not swallowed by an
unclosed opener.  A lexical or preprocessing failure still signals,
because recovery needs a token stream.

`tl-aldor-compile-file` selects the lowerer with `:parser`:

```elisp
(tl-aldor-compile-file "file.as" :parser 'reference) ; default, `-Fabn'
(tl-aldor-compile-file "file.as" :parser 'builtin)   ; in process
(tl-aldor-compile-file "file.as" :parser 'builtin :fallback nil)
```

The built-in path needs no `aldor` executable for the stages it covers;
the reference path and any fallback still need `aldor` and a FriCAS
algebra directory (`tl-aldor-available-p` reports both).  Neither path
loads `#library` `.ao` archive bodies; the built-in path reads installed
`.asy` export summaries for imported names and types and expands source
macros, but does not recover a type that neither the source nor its
expression shape supplies.  Those are named limits rather than silent
approximations.

On `dev`, `make bench` parses a generated source and prints token and
parse times so a change can be compared with the recorded run: 43,000
definitions
(1.21 MB) tokenised in 20.3 s and parsed in 31.3 s, 51.6 s in total.
The ERT suite keeps a smaller parse under a generous time bound so a
quadratic regression fails even when the numbers are not checked by
hand.

The one-call entry point is the autoloaded

```elisp
(tl-aldor-compile-file AS-FILE :output FILE :byte-compile t)
```

which returns the generated Emacs Lisp source string, writes it to
`:output`, and optionally byte-compiles it. It shells out to the real
Aldor compiler, so it needs `aldor` on `PATH` (or `tl-aldor-program`) plus
a FriCAS algebra directory; `tl-aldor-available-p` reports whether both are
present, and the Aldor tests skip when they are not. Pass
`:library "axllib"` to link against the smaller `axllib` library instead
of FriCAS (useful for tests that need its `SingleInteger` and `select`
support).

Control-flow nodes are lowered natively rather than through Aldor's
Foam-to-Lisp export. That export is incomplete for exactly the nodes that
matter here — `Throw` and `Catch` reach an `unhandled` fallback, `Protect`
is not emitted, `Delay` has no code generator, and the output depends on
the Foam Common Lisp runtime rather than the term-lisp reader. The
lowering therefore maps `Raise`/`Try` to the existing `Catch`/`Throw` IR,
adds `UnwindProtect` for `finally`, lowers `Select` to a single-evaluation
comparison chain, treats `Nothing` as the absent value, and provides a
memoized `Delay` thunk. `Quote` remains a named refusal because the Aldor
parser never constructs it (`'a,b'` is an `Enum` matchfix). The ABN
reader additionally resolves `exporter` and `original` syme refs and can
read a position through a copied syme.

### Source positions and scanning

The readers and the ABN producer share one representation of a source
position: the list `(FILE LINE COLUMN)`, with a 1-based line and a
0-based column.  That is the same list Aldor's ABN writer calls
`srcpos`, so a position read from the compiler and one produced by a
scanner compare with `equal`.  `tl-source-position-string`
(`termlisp-source.el`) renders it as `FILE:LINE:COLUMN`; a nil file
drops to `LINE:COLUMN`, which is what `termlisp-parse` has always
reported.  `termlisp-parse-file` now binds the file so its errors carry
it.

A scanner (`tl-source-from-string`, `tl-source-from-file`) is a
forward-only cursor over a string.  It keeps the index, line and column
that a hand-written lexer would otherwise track itself, and exposes only
grammar-free operations: `tl-source-peek`, `tl-source-advance`,
`tl-source-match`, `tl-source-skip-while`, `tl-source-skip-chars`,
`tl-source-slice` and `tl-source-error`.  Character classes stay in the
lexer that defines them; nothing here knows Aldor or term-lisp syntax.

Producers build ABN nodes with `tl-abn-node`, add annotations with
`tl-abn-annotate`, and make resolved identifiers with `tl-abn-id`.  These
produce the same annotation shapes the accessors and `tl-aldor-lower`
read, so a parser and the ABN reader feed the lowering identically.

### I/O

I/O is a State action over the world: the state is threaded through a
computation of the shape `s -> (a . s)`. A `TextReader` is a *box* holding
the remaining input, and `read!` pops one character off the front and
commits the rest. Characters are character codes (integers) and `eof` is
`-1`.

The prelude exposes `io-world`, `io-print`, `io-read-line`,
`io-read-file` and `run-io`.  `read-file` is the primitive that reads a
whole file; `io-read-file` is the IO action built on it, exactly as
`io-read-line` wraps `read-line`, so a program that reads a file as an
effect calls the action.  Readers and writers are the same box type, so
the erasing `f::TextReader` / `f::TextWriter` coercions are the identity.

Strings are indexed by character code: `string-ref`, `string->list` and
`list->string` all use the same representation as the I/O runtime.
`substring` takes a start and an end index, as R6RS does; the Aldor
runtime's own `substring` (start plus length) lives on the emitted-code
side and is not this primitive.

```lisp
(do (x <- (Just 1))
    (y <- (Just 2))
    (return (+ x y)))       ; => (Just 3)
```

## Reporting bugs

Report at <https://github.com/ningxilai/termlisp/issues>. There is no
issue template yet, so the report has to carry its own context. The
fastest one to write, and the fastest one to reproduce, is a form plus its
option plist:

1. **The smallest form that still fails**, as a single string. If it needs
   the prelude, say so; if it does not, prefer the version that does not.
2. **The option plist you used**, spelled out — `'(:type-check t)` versus
   `'(:elaborate t)` versus bare defaults produce genuinely different
   failures, and this is the single most commonly missing detail.
3. **The verbatim error message**, in full, including the
   `the signature says:` / `this clause gives:` lines if present. Message
   text is the diagnostic; paraphrasing it loses the part that matters.
4. **`C-h v emacs-version`**, since the floor is Emacs 27.1.

The macros in `test/test-support.el` — `tl-test-eval`, `tl-test-reject`,
`tl-test-covers` — are the shortest encoding of items 1 and 2. If your
report can be written as one of those, it is already a regression test.

For the Aldor front end, additionally say whether `tl-aldor-available-p`
returns non-nil and what `tl-aldor-program` is set to; that pipeline fails
in ways that look like language bugs and are not.

## Project layout

```
termlisp.el             ; entry point, public API, loader
termlisp-base.el        ; errors, options, environment struct
termlisp-reader.el      ; S-expression reader
termlisp-source.el      ; source positions and the scan cursor
termlisp-machine.el     ; runtime objects (thunks, closures, functions)
termlisp-pattern.el     ; pattern parsing and matching
termlisp-builtins.el    ; primitive functions
termlisp-numeric.el     ; R6RS-shaped numeric tower over Calc
termlisp-types.el       ; HM inference over the term graph
termlisp-kinds.el       ; kind inference
termlisp-free-vars.el   ; free type variables of a type graph
termlisp-ir-types.el    ; HM typing for the lowering IR
termlisp-resolve.el     ; unification-driven overload resolution
termlisp-elaborate.el   ; dictionary-passing elaborator
termlisp-exhaust.el     ; coverage / exhaustiveness checking
termlisp-eval.el        ; lazy TCO evaluator, macros, `do', top-level forms
termlisp-load.el        ; load .tls files into an environment
termlisp-graph.el       ; term-graph rewriting core
termlisp-graph-unify.el ; graph unification (union-find)
termlisp-dpo.el         ; Double-Pushout rewriting, simulated via SPO
termlisp-case.el        ; compiled-pattern dispatch
termlisp-nbe.el         ; normalization by evaluation
termlisp-abn.el         ; Aldor ABN reader
termlisp-aldor-prep.el  ; Aldor includer and conditional pass
termlisp-aldor-lexer.el ; Aldor source tokenizer
termlisp-aldor-linear.el ; Aldor pile layout
termlisp-aldor-parse.el ; Aldor recursive-descent parser
termlisp-aldor.el       ; Aldor -> termlisp lowering
termlisp-emit.el        ; termlisp IR -> Emacs Lisp
termlisp-io.el          ; State-monad I/O runtime
termlisp-repl.el        ; interactive REPL, `M-x termlisp-repl'
termlisp-prelude.tls    ; the standard prelude
```

### Branches

- `main` — the library only; no tests, no test-only support.
- `dev` — `main` plus the ERT test suite (`test/aldor-test.el`).

This document is shared by both, and it cites `test/…` throughout as
evidence — a quoted message means a test asserts it, which is the
strongest form of claim here. Those paths do not exist on `main`. To
follow a citation, check out `dev`, or browse
<https://github.com/ningxilai/termlisp/tree/dev/test>.

### Dependencies

Termlisp has no external packages: `termlisp.el`'s `Package-Requires`
names only Emacs itself (27.1). The exact numeric tower rides on Emacs
Calc, which ships with Emacs, and the monads and category classes are
implemented in `termlisp-prelude.tls`; there is no `cats` dependency. With
elpaca:

```elisp
(elpaca (termlisp :host github :repo "ningxilai/termlisp" :files (:defaults "*.tls")))
```

## Development

On `main`:

```
make compile   ; byte-compile
make clean     ; remove .elc files
```

The ERT suite, the extra gates and the benchmark live on `dev`: `make
test` runs the 1219 tests, `make gates` runs the byte-compile,
checkdoc-baseline, reader, autoload-prefix and kind-oracle checks in one
command, and `make bench` prints parse throughput.

## Scope

Two things this project has decided not to do. They are recorded here
because they are decisions rather than gaps, and because no other file in
the repository says them.

**Stage 4 is out of scope.** Quantitative type theory — a multiplicity on
every binder plus a separate linearity pass — along with universe levels,
totality checking and general proof search would amount to rewriting the
type layer, and on elisp the NbE performance it leans on has never been
established. QTT is in any case orthogonal to the Curry–Howard reading this
project is about: adding linearity moves it no closer, while costing the
whole type layer.

**`subst` and a primitive `rewrite` stay out of the core.** Both already
hold as inference rules over `Eq`, `Refl`, `sym` and `trans`, so they
need no universe, no new code and no library function — promoting them
to primitives would buy nothing the checker does not already do. The
top-level `rewrite` form does not change that: it extends a function's
clause list and is refused unless `tl-preserve-check` accepts the new
rule, so what it grows is definitions, not logic.

## License

GPL-3.0-or-later. See `LICENSE`.
