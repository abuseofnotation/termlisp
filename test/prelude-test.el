;;; prelude-test.el --- prelude, operator and monad regression -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; Every form the prelude is expected to support, each in its own
;; test: booleans, pairs, Peano naturals, the hlisp operators, the

;;; Code:

(require 'test-support)

;;; Prelude, operators, monads, list library, builtins

(tl-test-eval tl-prelude-true "true" "True")
(tl-test-eval tl-prelude-false "false" "False")
(tl-test-eval tl-prelude-if-true "(if True 1 2)" "1")
(tl-test-eval tl-prelude-if-false "(if False 1 2)" "2")
(tl-test-eval tl-prelude-not-true "(not True)" "False")
(tl-test-eval tl-prelude-not-false "(not False)" "True")
(tl-test-eval tl-prelude-and-tt "(and True True)" "True")
(tl-test-eval tl-prelude-and-tf "(and True False)" "False")
(tl-test-eval tl-prelude-and-false "(and False 1)" "False")
(tl-test-eval tl-prelude-or-ft "(or False True)" "True")
(tl-test-eval tl-prelude-or-ff "(or False False)" "False")
(tl-test-eval tl-prelude-cons "(cons 1 2)" "(Pair 1 2)")
(tl-test-eval tl-prelude-car "(car (Pair 1 2))" "1")
(tl-test-eval tl-prelude-cdr "(cdr (Pair 1 2))" "2")
(tl-test-eval tl-prelude-zero "zero" "Zero")
(tl-test-eval tl-prelude-one "one" "(Succ Zero)")
(tl-test-eval tl-prelude-two "two" "(Succ (Succ Zero))")
(tl-test-eval tl-prelude-plus "(plus two two)" "(Succ (Succ (Succ (Succ Zero))))")
(tl-test-eval tl-prelude-t "(= 1 1)" "True")
(tl-test-eval tl-prelude-f "(= 1 2)" "False")
(tl-test-eval tl-prelude-xor-tf "(xor True False)" "True")
(tl-test-eval tl-prelude-xor-tt "(xor True True)" "False")
(tl-test-eval tl-prelude-xor-f "(xor False 1)" "False")
(tl-test-eval tl-prelude-null-nil "(null? Nil)" "True")
(tl-test-eval tl-prelude-null-cons "(null? (Cons 1 Nil))" "False")
(tl-test-eval tl-prelude-map "(map 5 (lambda (x) (+ x 1)))" "6")
(tl-test-eval tl-prelude-monad-return-maybe "(monad-return MaybeDict 1)" "(Just 1)")
(tl-test-eval tl-prelude-monad-return-nothing "(monad-return MaybeDict Nothing)" "(Just Nothing)")
(tl-test-eval tl-prelude-monad-bind-just "(monad-bind MaybeDict (Just 1) maybe-return)" "(Just 1)")
(tl-test-eval tl-prelude-monad-bind-nothing "(monad-bind MaybeDict Nothing maybe-return)" "Nothing")
(tl-test-eval tl-prelude-monad-bind-list "(monad-bind ListDict (Cons 1 Nil) list-return)" "(Cons 1 Nil)")
(tl-test-eval tl-prelude-monad-fmap-maybe "(monad-fmap MaybeDict (lambda (x) (+ x 1)) (Just 4))" "(Just 5)")
(tl-test-eval tl-prelude-monad-conjoint-maybe "(monad-conjoint MaybeDict (Just (Just 5)))" "(Just 5)")
(tl-test-eval tl-prelude-monad-conjoint-list "(monad-conjoint ListDict (Cons (Cons 1 Nil) (Cons (Cons 2 Nil) Nil)))" "(Cons 1 (Cons 2 Nil))")
(tl-test-eval tl-prelude-state-return "((state-return 1) 5)" "(Pair 1 5)")
(tl-test-eval tl-prelude-state-get "((state-get) 5)" "(Pair 5 5)")
(tl-test-eval tl-prelude-state-put "((state-put 9) 5)" "(Pair Unit 9)")
(tl-test-eval tl-prelude-state-bind "((state-bind (state-get) (lambda (s) (state-return (+ s 1)))) 5)" "(Pair 6 5)")
(tl-test-eval tl-prelude-state-fmap "((state-fmap (lambda (x) (* x 2)) (state-return 21)) 0)" "(Pair 42 0)")
(tl-test-eval tl-prelude-reader-ask "((reader-ask) 42)" "42")
(tl-test-eval tl-prelude-reader-return "((reader-return 1) 42)" "1")
(tl-test-eval tl-prelude-reader-bind "((reader-bind (reader-ask) (lambda (r) (reader-return (+ r 1)))) 42)" "43")
(tl-test-eval tl-prelude-head "(head (Cons 1 Nil))" "1")
(tl-test-eval tl-prelude-tail "(tail (Cons 1 (Cons 2 Nil)))" "(Cons 2 Nil)")
(tl-test-eval tl-prelude-length "(length (Cons 1 (Cons 2 Nil)))" "2" '(:elaborate t))
(tl-test-eval tl-prelude-append "(append (Cons 1 Nil) (Cons 2 Nil))" "(Cons 1 (Cons 2 Nil))")
(tl-test-eval tl-prelude-map-list "(map-list (lambda (x) (* x 2)) (Cons 1 (Cons 2 Nil)))" "(Cons 2 (Cons 4 Nil))")
(tl-test-eval tl-prelude-filter "(filter (lambda (x) (< x 2)) (Cons 1 (Cons 2 (Cons 3 Nil))))" "(Cons 1 Nil)")
(tl-test-eval tl-prelude-foldr "(foldr (lambda (x acc) (+ x acc)) 0 (Cons 1 (Cons 2 Nil)))" "3" '(:elaborate t))
(tl-test-eval tl-prelude-foldl "(foldl (lambda (z x) (+ z x)) 0 (Cons 1 (Cons 2 Nil)))" "3")
(tl-test-eval tl-prelude-foldl-with-builtin "(foldl + 0 (Cons 1 (Cons 2 Nil)))" "3")
(tl-test-eval tl-prelude-reverse "(reverse (Cons 1 (Cons 2 Nil)))" "(Cons 2 (Cons 1 Nil))")
(tl-test-eval tl-prelude-sort "(sort (Cons 3 (Cons 1 (Cons 2 Nil))))" "(Cons 1 (Cons 2 (Cons 3 Nil)))")
(tl-test-eval tl-prelude-assertequal-t "(assertEqual 1 1)" "True")
(tl-test-eval tl-prelude-assertequal-f "(assertEqual 1 2)" "False")
(tl-test-eval tl-prelude-op-plus "(+ 1 2)" "3")
(tl-test-eval tl-prelude-op-minus "(- 5 3)" "2")
(tl-test-eval tl-prelude-op-times "(* 4 3)" "12")
(tl-test-eval tl-prelude-op-divide "(/ 8 2)" "4")
(tl-test-eval tl-prelude-op-lt "(< 1 2)" "True")
(tl-test-eval tl-prelude-op-lte "(<= 2 2)" "True")
(tl-test-eval tl-prelude-op-gt "(> 1 2)" "False")
(tl-test-eval tl-prelude-op-gte "(>= 2 2)" "True")
(tl-test-eval tl-prelude-sin "(sin 0)" "0")
(tl-test-eval tl-prelude-cos "(cos 0)" "1")
(tl-test-eval tl-prelude-tan "(tan 0)" "0")
(tl-test-eval tl-prelude-exp "(exp 0)" "1")
(tl-test-eval tl-prelude-log "(log 1)" "0")
(tl-test-eval tl-prelude-sqrt "(sqrt 4)" "2")
(tl-test-eval tl-prelude-format-int "(format \"~a\" 5)" "5")
(tl-test-eval tl-prelude-format-bool "(format \"~a\" True)" "True")
;; A constructor application has no Aldor OutputType here, and it used
;; to fall through to `%s', which printed the argument thunks and the
;; environment they close over instead of the value.  These two are the
;; regression: one bare constructor, one nested inside a list, where the
;; list branch had no way to reach it.
(tl-test-eval tl-prelude-format-constructor
              "(format \"~a\" (Succ Zero))" "(Succ Zero)")
(tl-test-eval tl-prelude-format-list-of-constructors
              "(format \"~a\" (Cons (Succ Zero) Nil))" "[(Succ Zero)]")
(tl-test-eval tl-prelude-string-join "(string-join (list \"a\" \"b\"))" "ab")
(tl-test-eval tl-prelude-string-list "(string->list \"ab\")" "(Cons 97 (Cons 98 Nil))")
(tl-test-eval tl-prelude-list-string "(list->string (string->list \"ab\"))" "ab")
(tl-test-eval tl-prelude-string-length "(string-length \"abc\")" "3" '(:type-check t))
(tl-test-eval tl-prelude-string-ref "(string-ref \"abc\" 1)" "98" '(:type-check t))
(tl-test-eval tl-prelude-substring "(substring \"abcdef\" 1 4)" "bcd" '(:type-check t))
(tl-test-reject tl-prelude-reject-string-ref-range
                "(string-ref \"abc\" 3)" "out of range" '(:type-check t))
(tl-test-reject tl-prelude-reject-substring-bounds
                "(substring \"abc\" 2 1)" "out of range" '(:type-check t))
(tl-test-reject tl-prelude-reject-string-ref-index
                "(string-ref \"abc\" \"1\")" "Cannot apply" '(:type-check t))

;; Reading a file is an effect; the prelude wraps the primitive in an IO
;; action, and `run-io' plus `car' is how the prelude's own State model
;; hands the answer back.
(ert-deftest tl-prelude-io-read-file ()
  "`io-read-file' reads the whole file when the action is run."
  (let ((file (make-temp-file "tl-io-read" nil ".txt")))
    (unwind-protect
        (progn
          (with-temp-file file (insert "line one\nline two"))
          (should (equal (tl-test--render
                          (format "(car (run-io (io-read-file %S)))" file)
                          '(:type-check t))
                         "line one\nline two")))
      (delete-file file))))

(tl-test-reject tl-prelude-read-file-missing
                "(read-file \"/nonexistent/termlisp-read-file\")"
                "read-file:")
(tl-test-eval tl-prelude-list-variadic "(list 1 2 3)" "(Cons 1 (Cons 2 (Cons 3 Nil)))")
(tl-test-eval tl-prelude-list-nullary "(list)" "Nil")
(tl-test-eval tl-prelude-seq "(seq 1 2)" "2")
(tl-test-eval tl-prelude-first "(first (Cons 1 Nil))" "1")
(tl-test-eval tl-prelude-rest "(rest (Cons 1 (Cons 2 Nil)))" "(Cons 2 Nil)")
(tl-test-eval tl-prelude-empty-t "(empty? Nil)" "True")
(tl-test-eval tl-prelude-empty-f "(empty? (Cons 1 Nil))" "False")
(tl-test-eval tl-prelude-builtin-as-value "((lambda (f) (f 1 2)) +)" "3")
(tl-test-eval tl-prelude-builtin-first-as-value "((lambda (f) (f (Cons 1 Nil))) first)" "1")
(tl-test-eval tl-prelude-fmap-maybe "(fmap (lambda (x) (+ x 1)) (Just 4))" "(Just 5)" '(:elaborate t))
(tl-test-eval tl-prelude-fmap-list "(fmap (lambda (x) (+ x 1)) (Cons 1 (Cons 2 Nil)))" "(Cons 2 (Cons 3 Nil))" '(:elaborate t))
(tl-test-eval tl-prelude-fmap-nothing "(fmap (lambda (x) (+ x 1)) Nothing)" "Nothing" '(:elaborate t))
(tl-test-eval tl-prelude-num-add "(num-add 1 2)" "3" '(:elaborate t))
(tl-test-eval tl-prelude-num-sub "(num-sub 5 2)" "3" '(:elaborate t))
(tl-test-eval tl-prelude-num-mul "(num-mul 3 4)" "12" '(:elaborate t))
(tl-test-eval tl-prelude-do-single-bind-maybe "(do (x <- (Just 1)) (return x))" "(Just 1)" '(:elaborate t))
(tl-test-eval tl-prelude-do-single-bind-list "(do (x <- (Cons 1 (Cons 2 Nil))) (return (* x 10)))" "(Cons 10 (Cons 20 Nil))" '(:elaborate t))
(tl-test-eval tl-prelude-sin-composes "(sin (sin 1))" "0.7456241416655579" '(:type-check t))
(tl-test-reject tl-prelude-reject-1-true "(+ 1 True)" "Cannot apply" '(:type-check t))
(tl-test-reject tl-prelude-reject-cos-true "(cos True)" "Cannot apply" '(:type-check t))
(tl-test-reject tl-prelude-reject-string-list-42 "(string->list 42)" "Cannot apply" '(:type-check t))
(tl-test-reject tl-prelude-reject-list-1-true "(list 1 True)" "Cannot apply" '(:type-check t))

;;; Integer and float arithmetic

;; Every primitive here carried a type scheme already and nothing
;; behind it: the call typechecked and then rendered back as source,
;; stuck.  These pin the runtimes under `:type-check t', because the
;; promise that was broken was the scheme's.
(tl-test-eval tl-arith-quo "(quo 7 2)" "3" '(:type-check t))
(tl-test-eval tl-arith-quo-toward-zero "(quo -7 2)" "-3" '(:type-check t))
;; `quo' truncates a float too -- elisp `truncate' behind it -- and
;; that is what makes a floor spellable in term-lisp at all.
(tl-test-eval tl-arith-quo-truncates-a-float "(quo 7.5 1)" "7" '(:type-check t))
(tl-test-eval tl-arith-quo-truncates-a-negative-float "(quo -7.5 1)" "-7"
              '(:type-check t))
;; ...and this is that spelling, kept honest: expressible (the round
;; compared all three roundings against the primitives on an
;; 18-float battery, every one equal) and shipped as primitives
;; anyway, for emit parity and exactness.
(tl-test-eval tl-arith-floor-is-spellable-over-quo
  "(define (floor-spelled x)
     (if (and (< x 0) (> (quo x 1) x)) (- (quo x 1) 1) (quo x 1)))
   (and (= (floor-spelled -7.5) (floor -7.5))
        (= (floor-spelled 7.5) (floor 7.5)))"
  "True" '(:type-check t))
(tl-test-eval tl-arith-mod-floors "(mod -7 2)" "1" '(:type-check t))
(tl-test-eval tl-arith-cl-gcd "(cl-gcd -12 18)" "6" '(:type-check t))
(tl-test-eval tl-arith-expt-bignum "(^ 2 100)"
              "1267650600228229401496703205376" '(:type-check t))
(tl-test-eval tl-arith-zero-true "(zero? 0)" "True" '(:type-check t))
(tl-test-eval tl-arith-zero-false "(zero? 3)" "False" '(:type-check t))
(tl-test-eval tl-arith-even-true "(even? 4)" "True" '(:type-check t))
(tl-test-eval tl-arith-even-false "(even? 5)" "False" '(:type-check t))
(tl-test-eval tl-arith-odd-true "(odd? 5)" "True" '(:type-check t))
(tl-test-eval tl-arith-neq-true "(neq 1 2)" "True" '(:type-check t))
(tl-test-eval tl-arith-neq-false "(neq 2 2)" "False" '(:type-check t))
(tl-test-eval tl-arith-floor "(floor 7.5)" "7.0" '(:type-check t))
(tl-test-eval tl-arith-ceiling "(ceiling 7.2)" "8.0" '(:type-check t))
(tl-test-eval tl-arith-truncate "(truncate 7.9)" "7.0" '(:type-check t))
;; `round' halves to even -- elisp's rule, and now the prelude's.
(tl-test-eval tl-arith-round-half-to-even "(round 2.5)" "2.0" '(:type-check t))
;; An inexact input keeps its inexactness, so a negative value that
;; rounds to zero keeps the sign too, as Chez does.
(tl-test-eval tl-arith-floor-negative-zero-sign "(round -0.4)" "-0.0")
(tl-test-eval tl-arith-truncate-negative-zero-sign "(truncate -0.4)" "-0.0")
(tl-test-eval tl-arith-ceiling-negative-zero-sign "(ceiling -0.4)" "-0.0")
(tl-test-reject tl-arith-quo-by-zero "(quo 7 0)" "Division by zero" '(:type-check t))
(tl-test-reject tl-arith-mod-by-zero "(mod 7 0)" "Division by zero" '(:type-check t))

;; The library the primitives feed.  Default options here: these are
;; value pins, and every one of the checked tests above has already
;; loaded and typechecked the prelude that defines them.
(tl-test-eval tl-arith-abs-negative "(abs -3)" "3")
(tl-test-eval tl-arith-abs-positive "(abs 3)" "3")
(tl-test-eval tl-arith-signum-negative "(signum -3)" "-1")
(tl-test-eval tl-arith-signum-zero "(signum 0)" "0")
(tl-test-eval tl-arith-signum-positive "(signum 3)" "1")
(tl-test-eval tl-arith-min "(min 3 5)" "3")
(tl-test-eval tl-arith-max "(max 3 5)" "5")
(tl-test-eval tl-arith-positive-true "(positive? 1)" "True")
(tl-test-eval tl-arith-negative-true "(negative? -1)" "True")
(tl-test-eval tl-arith-square "(square 7)" "49")
(tl-test-eval tl-arith-rem-toward-zero "(rem -7 2)" "-1")
(tl-test-eval tl-arith-rem-positive-divisor "(rem 7 -2)" "1")
(tl-test-eval tl-arith-div-floors "(div -7 2)" "-4")
(tl-test-eval tl-arith-div-positive "(div 7 2)" "3")
;; The section's own claim, checked at the value level: each pair
;; rebuilds its dividend whatever the signs, which is the difference
;; between `quo' and `div' made observable.
(tl-test-eval tl-arith-quo-rem-rebuild-the-dividend
              "(+ (* (quo -7 2) 2) (rem -7 2))" "-7")
(tl-test-eval tl-arith-div-mod-rebuild-the-dividend
              "(+ (* (div -7 2) 2) (mod -7 2))" "-7")
(tl-test-eval tl-arith-gcd "(gcd 12 18)" "6")
(tl-test-eval tl-arith-lcm "(lcm 4 6)" "12")
(tl-test-eval tl-arith-lcm-zero-is-zero "(lcm 0 5)" "0")
;; 20! exceeds a fixnum, so this pins the arbitrary-width Integer an
;; interpreter's `IntegerVal' is supposed to have.  `factorial' is a
;; primitive, not a prelude definition: the locality law refuses an
;; Int accumulator loop (see the note in termlisp-builtins).
(tl-test-eval tl-arith-factorial "(factorial 10)" "3628800" '(:type-check t))
(tl-test-eval tl-arith-factorial-bignum "(factorial 20)"
              "2432902008176640000" '(:type-check t))
(tl-test-eval tl-arith-sum "(sum (list 1 2 3))" "6")
(tl-test-eval tl-arith-product "(product (list 2 3 4))" "24")

;; The Calc tower, first-class: a bigfloat is a value with a printed
;; form of its own, a working precision chosen per construction, and a
;; place in the cross-representation order.
(tl-test-eval tl-arith-bigfloat-prints-exactly "(tl-bigfloat 0.1 25)"
              "0.1000000000000000055511151" '(:type-check t))
(tl-test-eval tl-arith-bigfloat-rounds-to-working-precision
              "(tl-bigfloat 12345 2)" "12000" '(:type-check t))
(tl-test-eval tl-arith-bigfloat-inexact-quotient
              "(tl-num-div (tl-bigfloat 1 10) 3)" "0.333333333333" '(:type-check t))
(tl-test-eval tl-arith-num-less-native "(tl-num-less? 1 2)" "True" '(:type-check t))
;; 0.1 at 25 digits is the double's exact value, a hair above a tenth;
;; the order sees what a rounded comparison would miss.
(tl-test-eval tl-arith-num-less-cross-precision
              "(tl-num-less? (tl-bigfloat 0.1 5) (tl-bigfloat 0.1 25))"
              "True" '(:type-check t))
(tl-test-eval tl-arith-num-less-cross-precision-mirror
              "(tl-num-less? (tl-bigfloat 0.1 25) (tl-bigfloat 0.1 5))"
              "False" '(:type-check t))
;; Equal values normalise alike at any precision, so `=' holds.
(tl-test-eval tl-arith-bigfloat-canonical-equality
              "(= (tl-bigfloat 5 5) (tl-bigfloat 5 10))" "True" '(:type-check t))
(tl-test-reject tl-arith-bigfloat-rejects-zero-precision
                "(tl-bigfloat 2 0)" "bigfloat precision" '(:type-check t))
(tl-test-reject tl-arith-num-less-complex
                "(tl-num-less? (tl-complex 1 2) 1)" "Complex numbers have no order"
                '(:type-check t))

;;; The R6RS-style number tower

;; Exact rationals and rectangular complex numbers are reader literals,
;; values of the same tower the Calc primitives already carried.  The
;; `:type-check t' cases also pin that a tower literal is a value and
;; not an application of a constructor named `frac' or `cplx'.
(tl-test-eval tl-tower-rational-literal "1/2" "1/2" '(:type-check t))
(tl-test-eval tl-tower-rational-literal-normalises "2/4" "1/2" '(:type-check t))
(tl-test-eval tl-tower-rational-literal-sign "-3/6" "-1/2" '(:type-check t))
(tl-test-eval tl-tower-rational-addition "(+ 1/2 1/3)" "5/6" '(:type-check t))
(tl-test-eval tl-tower-exact-division "(/ 1 3)" "1/3" '(:type-check t))
(tl-test-eval tl-tower-complex-literal "1+2i" "1+2i" '(:type-check t))
(tl-test-eval tl-tower-complex-unit-imaginary "1+i" "1+i" '(:type-check t))
(tl-test-eval tl-tower-complex-negative-unit "1-i" "1-i" '(:type-check t))
(tl-test-eval tl-tower-complex-parts "(and (= (real-part 1+i) 1)
                                            (= (imag-part 1+i) 1))"
              "True" '(:type-check t))
(tl-test-eval tl-tower-imaginary-unit "(* +i +i)" "-1" '(:type-check t))
(tl-test-eval tl-tower-not-a-bare-i
              "(let ((i 41)) (+ i 1))" "42" '(:type-check t))
;; `and' is a two-argument prelude function, so these conjuncts nest.
(tl-test-eval tl-tower-number-predicates
              "(and (number? 1/2)
                    (and (complex? 1/2)
                         (and (real? 1/2)
                              (and (rational? 1/2)
                                   (and (not (integer? 1/2))
                                        (and (integer? 4/2)
                                             (and (exact? 1/2)
                                                  (not (inexact? 1/2)))))))))"
              "True" '(:type-check t))
(tl-test-eval tl-tower-exactness-predicates
              "(and (exact? 1+2i)
                    (and (not (exact? 1.0)) (inexact? 1.0)))"
              "True" '(:type-check t))
;; A predicate is false of a non-number, not an error.
(tl-test-eval tl-tower-predicates-answer-false
              "(and (not (number? True))
                    (and (not (real? \"x\"))
                         (and (not (integer? Nil))
                              (and (not (exact? True))
                                   (and (not (nan? True))
                                        (not (finite? \"x\")))))))"
              "True" '(:type-check t))
(tl-test-eval tl-tower-numerator "(numerator 6/4)" "3" '(:type-check t))
(tl-test-eval tl-tower-denominator "(denominator 6/4)" "2" '(:type-check t))
(tl-test-eval tl-tower-real-part "(real-part 1+2i)" "1" '(:type-check t))
(tl-test-eval tl-tower-imag-part "(imag-part 1+2i)" "2" '(:type-check t))
(tl-test-eval tl-tower-magnitude "(magnitude 3+4i)" "5" '(:type-check t))
(tl-test-eval tl-tower-make-rectangular "(make-rectangular 1 2)" "1+2i"
              '(:type-check t))
(tl-test-eval tl-tower-make-polar "(make-polar 2 0)" "2" '(:type-check t))
(tl-test-eval tl-tower-exact-conversion "(exact 0.5)" "1/2" '(:type-check t))
(tl-test-eval tl-tower-inexact-conversion "(inexact 1/2)" "0.5" '(:type-check t))
(tl-test-eval tl-tower-numeric-equality
              "(and (= 1 1.0) (and (= 1/2 0.5) (= 1+2i 1+2i)))"
              "True" '(:type-check t))
(tl-test-eval tl-tower-order
              "(and (< 1/2 2/3) (and (<= 1/2 1/2) (not (< 2/3 1/2))))"
              "True" '(:type-check t))
(tl-test-eval tl-tower-number-to-string "(number->string 1/3)" "1/3"
              '(:type-check t))
;; The optional radix rides on a variadic HM scheme, so the static
;; check keeps working for the two-argument form.
(tl-test-eval tl-tower-number-to-string-radix "(number->string 255 16)" "ff"
              '(:type-check t))
(tl-test-eval tl-tower-string-to-number "(string->number \"1/3\")" "1/3"
              '(:type-check t))
(tl-test-eval tl-tower-string-to-complex "(string->number \"1+2i\")" "1+2i"
              '(:type-check t))
(tl-test-eval tl-tower-string-to-unit-complex "(string->number \"1+i\")" "1+i"
              '(:type-check t))
(tl-test-eval tl-tower-string-to-number-failure "(string->number \"oops\")"
              "False" '(:type-check t))
(tl-test-eval tl-tower-quotient "(quotient -7 2)" "-3" '(:type-check t))
(tl-test-eval tl-tower-remainder "(remainder -7 2)" "-1" '(:type-check t))
(tl-test-eval tl-tower-modulo "(modulo -7 2)" "1" '(:type-check t))
(tl-test-eval tl-tower-expt-negative "(expt 2 -3)" "1/8" '(:type-check t))
(tl-test-eval tl-tower-caret-negative "(^ 2 -3)" "1/8" '(:type-check t))
(tl-test-eval tl-tower-floor-fraction "(floor 7/2)" "3" '(:type-check t))
(tl-test-eval tl-tower-ceiling-fraction "(ceiling 7/2)" "4" '(:type-check t))
(tl-test-eval tl-tower-round-fraction "(round 5/2)" "2" '(:type-check t))
(tl-test-eval tl-tower-quo-fraction "(quo 7/2 1)" "3" '(:type-check t))
(tl-test-eval tl-tower-mod-fraction "(mod -7/2 2)" "1/2" '(:type-check t))
(tl-test-reject tl-tower-division-by-zero "(/ 1 0)" "Division by zero"
                '(:type-check t))
(tl-test-reject tl-tower-quotient-by-zero "(quotient 1 0)" "Division by zero"
                '(:type-check t))

;;; IEEE special values, exactness, and the remaining numeric procedures

(tl-test-eval tl-tower-reciprocal-zero "(/ 1 0.0)" "+inf.0")
(tl-test-eval tl-tower-div-exact-zero-by-inexact-zero "(/ 0 0.0)" "0")
(tl-test-eval tl-tower-div-inexact-zero-by-inexact-zero "(/ 0.0 0.0)"
              "+nan.0")
(tl-test-eval tl-tower-exact-zero-times-nan "(* 0 +nan.0)" "0")
(tl-test-eval tl-tower-inexact-zero-times-nan "(* 0.0 +nan.0)" "+nan.0")
(tl-test-eval tl-tower-add-nan "(+ 0 +nan.0)" "+nan.0")
(tl-test-eval tl-tower-max-nan "(max +nan.0 1)" "+nan.0")
(tl-test-eval tl-tower-max-inexact-contagion "(max 3.9 4)" "4.0")
(tl-test-eval tl-tower-min-inexact-contagion "(min 1 2.0)" "1.0")
(tl-test-eval tl-tower-max-signed-zero "(max -0.0 0.0)" "0.0")
(tl-test-eval tl-tower-max-signed-zero-reverse "(max 0.0 -0.0)" "-0.0")
(tl-test-eval tl-tower-sqrt-exact "(sqrt 4)" "2")
(tl-test-eval tl-tower-sqrt-exact-fraction "(sqrt 1/4)" "1/2")
(tl-test-eval tl-tower-sqrt-negative-exact "(sqrt -4)" "0+2i")
(tl-test-eval tl-tower-sqrt-negative-infinity "(sqrt -inf.0)" "0.0+inf.0i")
(tl-test-eval tl-tower-sqrt-infinity "(sqrt +inf.0)" "+inf.0")
(tl-test-eval tl-tower-sqrt-inexact-fraction "(sqrt 2/3)"
              "0.816496580927726")
(tl-test-eval tl-tower-exp-zero "(exp 0)" "1")
(tl-test-eval tl-tower-log-one "(log 1)" "0")
(tl-test-eval tl-tower-log-negative "(log -1)"
              "0.0+3.141592653589793i")
(tl-test-eval tl-tower-sin-zero "(sin 0)" "0")
(tl-test-eval tl-tower-cos-zero "(cos 0)" "1")
(tl-test-eval tl-tower-tan-zero "(tan 0)" "0")
(tl-test-eval tl-tower-asin-one "(asin 1)" "1.5707963267948966")
(tl-test-eval tl-tower-acos-one "(acos 1)" "0")
(tl-test-eval tl-tower-atan-two-arguments "(atan 1 2)"
              "0.4636476090008061")
(tl-test-eval tl-tower-atan-signed-zero "(atan -0.0 -1.0)"
              "-3.141592653589793")
(tl-test-eval tl-tower-rationalize-fraction "(rationalize 1/3 1/100)" "1/3")
(tl-test-eval tl-tower-rationalize-integer "(rationalize 3 1)" "2")
(tl-test-eval tl-tower-rationalize-infinities "(rationalize +inf.0 -inf.0)"
              "+inf.0")
(tl-test-eval tl-tower-rationalize-infinite-error "(rationalize 1 +inf.0)"
              "0.0")
(tl-test-eval tl-tower-gcd-inexact-contagion "(gcd 5.0 7)" "1.0")
(tl-test-eval tl-tower-lcm-inexact-contagion "(lcm 32.0 -36)" "288.0")
(tl-test-eval tl-tower-lcm-zero-inexact "(lcm 0 5.0)" "0.0")
(tl-test-reject tl-tower-gcd-rejects-fraction "(gcd 1/2 1/3)" "integer")
(tl-test-eval tl-tower-number-to-string-binary-float "(number->string 0.25 2)"
              "0.01")
(tl-test-eval tl-tower-number-to-string-hex-float "(number->string 0.1 16)"
              "0.1999999999999a")
(tl-test-eval tl-tower-number-to-string-special-radix
              "(number->string +inf.0 16)" "+inf.0")
(tl-test-eval tl-tower-string-to-exact-decimal "(string->number \"#e1.5\")"
              "3/2")
(tl-test-eval tl-tower-string-to-inexact-integer "(string->number \"#i10\")"
              "10.0")
(tl-test-eval tl-tower-string-to-hex-float "(string->number \"#x1.8\")" "1.5")
(tl-test-eval tl-tower-string-to-polar-error "(string->number \"1@2\")"
              "-0.4161468365471424+0.9092974268256817i")
(tl-test-eval tl-tower-string-to-exact-special "(string->number \"#e+inf.0\")"
              "False")
(tl-test-eval tl-tower-string-rejects-bare-coefficient
              "(string->number \"2i\")" "False")
(tl-test-eval tl-tower-string-rejects-exponent-imaginary
              "(string->number \"1e2i\")" "False")
(tl-test-eval tl-tower-string-accepts-precision "(string->number \"1.0|53\")"
              "1.0")
(tl-test-eval tl-tower-exact-complex "(exact 1.0+0.0i)" "1")
(tl-test-eval tl-tower-inexact-complex "(inexact 1+2i)" "1.0+2.0i")
(tl-test-eval tl-tower-div0-inexact-zero "(div0 5 0.0)" "+inf.0")
(tl-test-eval tl-tower-mod0-inexact-zero "(mod0 5 0.0)" "+nan.0")
(tl-test-eval tl-tower-div-infinite "(div 5 +inf.0)" "0.0")
(tl-test-eval tl-tower-mod-infinite "(mod 5 +inf.0)" "+nan.0")
(tl-test-eval tl-tower-number-to-string-binary-fraction
              "(number->string 0.25 2)" "0.01")
(tl-test-eval tl-tower-number-to-string-base-three
              "(number->string 0.5 3)"
              "0.1111111111111111111111111111111112")
(tl-test-eval tl-tower-number-to-string-base-three-roundtrip
              "(= 0.5 (string->number (number->string 0.5 3) 3))"
              "True")
(tl-test-eval tl-tower-number-to-string-base-six-roundtrip
              "(= 123.456 (string->number (number->string 123.456 6) 6))"
              "True")
;; In radix 19 and above `i' is a digit, so a trailing `i' is part of
;; the real number rather than an imaginary suffix.
(tl-test-eval tl-tower-string-to-number-i-digit "(string->number \"0.i\" 36)"
              "0.5")
(tl-test-eval tl-tower-string-to-number-i-digit-integer "(string->number \"2i\" 36)"
              "90")
;; The special values need a sign; an unsigned `inf.0' is not one.
(tl-test-eval tl-tower-string-to-number-unsigned-inf
              "(string->number \"inf.0\")" "False")
(tl-test-eval tl-tower-string-to-number-inf-as-digits
              "(string->number \"+inf.0\" 36)" "24171.0")

;;; Mantissa width
;;
;; R6RS 4.2.8: `x|p' is the best binary floating-point approximation of
;; x using a p-bit significand.  The suffix makes the value inexact
;; unless `#e' asks for the exact rounded value.
(tl-test-eval tl-tower-mantissa-default-inexact "(string->number \"5|3\")"
              "5.0")
(tl-test-eval tl-tower-mantissa-rounds-down "(string->number \"77|1\")"
              "64.0")
(tl-test-eval tl-tower-mantissa-rounds-even "(string->number \"9|3\")"
              "8.0")
(tl-test-eval tl-tower-mantissa-negative "(string->number \"-10|3\")"
              "-10.0")
(tl-test-eval tl-tower-mantissa-zero-width "(string->number \"-1|0\")"
              "-0.0")
(tl-test-eval tl-tower-mantissa-exact "(string->number \"#e0.1|1\")" "1/8")
(tl-test-eval tl-tower-mantissa-exact-integer "(string->number \"#e12|0\")"
              "0")
(tl-test-eval tl-tower-mantissa-exact-53
              "(string->number \"#e99999999999999983222784|53\")"
              "99999999999999991611392")
(tl-test-eval tl-tower-mantissa-exact-54
              "(string->number \"#e99999999999999983222784|54\")"
              "99999999999999983222784")
(tl-test-eval tl-tower-mantissa-radix-16 "(string->number \"#x10|3\")"
              "16.0")
(tl-test-eval tl-tower-mantissa-complex-component
              "(string->number \"1.5|3+2.0|4i\")" "1.5+2.0i")
(tl-test-eval tl-tower-mantissa-refuses-ratio "(string->number \"1/2|3\")"
              "False")
(tl-test-eval tl-tower-mantissa-refuses-empty-width
              "(string->number \"1|\")" "False")
;; All R6RS exponent markers spell a decimal exponent, and a width
;; applies after them.
(tl-test-eval tl-tower-mantissa-marker-d "(string->number \"1d2|3\")" "96.0")
(tl-test-eval tl-tower-mantissa-marker-s "(string->number \"1s2|3\")" "96.0")
(tl-test-eval tl-tower-mantissa-marker-f "(string->number \"1f2|3\")" "96.0")
(tl-test-eval tl-tower-mantissa-marker-l "(string->number \"1l2|3\")" "96.0")
(tl-test-eval tl-tower-mantissa-marker-is-exponent "(string->number \"1d2\")"
              "100.0")
;; In a radix where the marker letter is a digit it is part of the
;; number; where it is not, it still marks the exponent.
(tl-test-eval tl-tower-mantissa-marker-hex-digit "(string->number \"#x1d2\")"
              "466")
(tl-test-eval tl-tower-mantissa-marker-hex-letter "(string->number \"#x1s2\")"
              "256.0")
;; A precision argument to `number->string' spells the width, and the
;; finite result still reads back as the same number.
(tl-test-eval tl-tower-number-to-string-precision
              "(number->string 0.1 10 53)" "0.1|53" '(:type-check t))
(tl-test-eval tl-tower-number-to-string-precision-100
              "(number->string 100.5 10 53)" "100.5|53" '(:type-check t))
(tl-test-eval tl-tower-number-to-string-precision-wide
              "(number->string 1e-310 10 60)" "1e-310|60")
(tl-test-eval tl-tower-number-to-string-precision-roundtrip
              "(= 0.1 (string->number (number->string 0.1 10 5)))" "True")
(tl-test-eval tl-tower-number-to-string-precision-complex
              "(number->string 1.0+2.0i 10 5)" "1.0|5+2.0|5i")
;; The width is the least one at least as large as the requested
;; precision for which the string reads back as the value.  The double
;; nearest 0.1 uses 52 significant bits, so a request for 5 still needs
;; 52, while 0.5 and 0.75 use one and two bits.
(tl-test-eval tl-tower-number-to-string-precision-least
              "(number->string 0.1 10 5)" "0.1|52")
(tl-test-eval tl-tower-number-to-string-precision-half
              "(number->string 0.5 10 5)" "0.5|5")
(tl-test-eval tl-tower-number-to-string-precision-few-digits
              "(number->string 0.75 10 2)" "0.8|2")
(tl-test-eval tl-tower-number-to-string-precision-few-digits-roundtrip
              "(= 0.75 (string->number (number->string 0.75 10 2)))" "True")
(tl-test-eval tl-tower-number-to-string-precision-negative-large
              "(= -6.244509265124294e54
                  (string->number (number->string -6.244509265124294e54 10 44)))"
              "True")
(tl-test-eval tl-tower-number-to-string-precision-subnormal
              "(number->string 1e-310 10 5)" "1e-310|45")
(tl-test-eval tl-tower-number-to-string-precision-integer-valued
              "(number->string 1e22 10 5)" "1e22|52")
(tl-test-eval tl-tower-number-to-string-subnormal "(number->string 5e-324)"
              "5e-324|1")
(tl-test-eval tl-tower-number-to-string-subnormal-wide
              "(number->string 1e-310)" "1e-310|45")
(tl-test-reject tl-tower-number-to-string-precision-exact
                "(number->string 1 10 24)" "precision")
(tl-test-reject tl-tower-number-to-string-precision-radix
                "(number->string 1.0 16 24)" "precision")
(tl-test-reject tl-tower-number-to-string-precision-zero
                "(number->string 1.0 10 0)" "Precision")
(tl-test-reject tl-tower-number-to-string-bad-radix
                "(number->string 255 1)" "Radix")
(tl-test-reject tl-tower-string-to-number-bad-radix
                "(string->number \"10\" 1)" "Radix")

;;; Fixed versus exponential notation

;; Chez writes a value exponentially once its leading digit reaches the
;; tenth power (or falls below the minus third) of the output radix, and
;; spells the exponent in that radix; everything else stays positional,
;; including every radix above ten, whose digits would collide with the
;; `e' marker.
(tl-test-eval tl-tower-notation-exponent-high "(number->string 1e10)"
              "1e10")
(tl-test-eval tl-tower-notation-fixed-high "(number->string 1e9)"
              "1000000000.0")
(tl-test-eval tl-tower-notation-exponent-low "(number->string 1e-4)"
              "1e-4")
(tl-test-eval tl-tower-notation-fixed-low "(number->string 0.001)"
              "0.001")
(tl-test-eval tl-tower-notation-negative "(number->string -1e10)"
              "-1e10")
(tl-test-eval tl-tower-notation-roundtrip
              "(= 1e10 (string->number (number->string 1e10)))" "True")
(tl-test-eval tl-tower-notation-binary-exponent
              "(number->string 1024.0 2)" "1e1010")
(tl-test-eval tl-tower-notation-binary-fixed
              "(number->string 512.0 2)" "1000000000.0")
(tl-test-eval tl-tower-notation-binary-fraction
              "(number->string 0.0625 2)" "1e-100")
(tl-test-eval tl-tower-notation-binary-fraction-fixed
              "(number->string 0.125 2)" "0.001")
(tl-test-eval tl-tower-notation-high-radix-positional
              "(number->string 1e10 16)" "2540be400.0")

;;; Scheme-style variadic operators

;; Lisp's operators take any number of operands.  The two-operand case
;; is what the prelude spells, and a longer call is rewritten into
;; nested two-operand calls before checking and before running, so the
;; static and dynamic answers are the same answer.
(tl-test-eval tl-variadic-sum "(+ 1 2 3 4)" "10" '(:type-check t))
(tl-test-eval tl-variadic-sum-empty "(+)" "0" '(:type-check t))
(tl-test-eval tl-variadic-sum-one "(+ 5)" "5" '(:type-check t))
(tl-test-eval tl-variadic-product "(* 2 3 4)" "24" '(:type-check t))
(tl-test-eval tl-variadic-product-empty "(*)" "1" '(:type-check t))
(tl-test-eval tl-variadic-difference "(- 10 1 2)" "7" '(:type-check t))
(tl-test-eval tl-variadic-negate "(- 5)" "-5" '(:type-check t))
(tl-test-eval tl-variadic-division "(/ 24 2 3)" "4" '(:type-check t))
(tl-test-eval tl-variadic-reciprocal "(/ 2)" "1/2" '(:type-check t))
(tl-test-eval tl-variadic-exact-sum "(+ 1/2 1/3 1/6)" "1" '(:type-check t))
(tl-test-eval tl-variadic-exact-product "(* 1/2 2 3)" "3" '(:type-check t))
(tl-test-eval tl-variadic-exact-division "(/ 1 2 3)" "1/6" '(:type-check t))
(tl-test-eval tl-variadic-less "(< 1 2 3)" "True" '(:type-check t))
(tl-test-eval tl-variadic-less-fails "(< 1 3 2)" "False" '(:type-check t))
(tl-test-eval tl-variadic-less-equal "(<= 1 1 2)" "True" '(:type-check t))
(tl-test-eval tl-variadic-greater "(> 3 2 1)" "True" '(:type-check t))
(tl-test-eval tl-variadic-greater-equal "(>= 3 3 1)" "True" '(:type-check t))
(tl-test-eval tl-variadic-equal "(= 1 1 1)" "True" '(:type-check t))
(tl-test-eval tl-variadic-equal-fails "(= 1 1 2)" "False" '(:type-check t))
(tl-test-eval tl-variadic-equal-crosses "(= 1 1.0 2/2)" "True" '(:type-check t))
(tl-test-eval tl-variadic-min "(min 3 1 2)" "1" '(:type-check t))
(tl-test-eval tl-variadic-max "(max 3 1 2)" "3" '(:type-check t))
(tl-test-eval tl-variadic-gcd "(gcd 12 18 24)" "6" '(:type-check t))
(tl-test-eval tl-variadic-gcd-empty "(gcd)" "0" '(:type-check t))
(tl-test-eval tl-variadic-lcm "(lcm 4 6 8)" "24" '(:type-check t))
(tl-test-eval tl-variadic-lcm-empty "(lcm)" "1" '(:type-check t))
(tl-test-eval tl-variadic-and "(and True True True)" "True" '(:type-check t))
(tl-test-eval tl-variadic-and-fails "(and True False True)" "False" '(:type-check t))
(tl-test-eval tl-variadic-or "(or False False True)" "True" '(:type-check t))
(tl-test-eval tl-variadic-or-fails "(or False False False)" "False" '(:type-check t))
(tl-test-eval tl-variadic-and-empty "(and)" "True" '(:type-check t))
(tl-test-eval tl-variadic-or-empty "(or)" "False" '(:type-check t))
(tl-test-eval tl-variadic-and-one "(and True)" "True" '(:type-check t))
(tl-test-eval tl-variadic-or-one "(or False)" "False" '(:type-check t))
(tl-test-eval tl-variadic-append
              "(append (Cons 1 Nil) (Cons 2 Nil) (Cons 3 Nil))"
              "(Cons 1 (Cons 2 (Cons 3 Nil)))" '(:type-check t))
(tl-test-eval tl-variadic-append-empty "(eq (append) Nil)" "True" '(:type-check t))
(tl-test-eval tl-variadic-string-append
              "(string-append \"a\" \"b\" \"c\")" "abc" '(:type-check t))
(tl-test-eval tl-variadic-string-append-empty
              "(eq (string-append) \"\")" "True" '(:type-check t))
;; A local binding shadows the operator, so its own arity is the
;; function's, not the rewrite's.
(tl-test-eval tl-variadic-shadowing
              "(let ((+ (lambda (a b) (- a b)))) (+ 5 3))" "2" '(:type-check t))
;; Arity errors are raised before either checker or evaluator sees the
;; rewritten form, so the message names the operator the user wrote.
(tl-test-reject tl-variadic-difference-arity "(-)" "- expects at least one argument"
                '(:type-check t))
(tl-test-reject tl-variadic-division-arity "(/)" "/ expects at least one argument"
                '(:type-check t))
(tl-test-reject tl-variadic-comparison-arity "(< 1)"
                "< expects at least 2 arguments" '(:type-check t))
(tl-test-reject tl-variadic-equality-arity "(= 1)"
                "= expects at least 2 arguments" '(:type-check t))
(tl-test-reject tl-variadic-min-arity "(min)"
                "min expects at least 1 argument" '(:type-check t))

;;; Variadic lambdas
;;
;; A dotted tail collects the remaining arguments as an ordinary
;; homogeneous `List', the way Scheme's rest parameter does.  The call
;; site sees a `->*' type, so exactly the fixed arguments mean an empty
;; tail rather than a partial application, and a function that merely
;; *returns* a variadic function is not mistaken for one.
(tl-test-eval tl-variadic-lambda-collects
              "(define (collect . xs) xs) (collect 1 2 3)"
              "(Cons 1 (Cons 2 (Cons 3 Nil)))" '(:type-check t))
(tl-test-eval tl-variadic-lambda-empty
              "(define (collect . xs) xs) (collect)"
              "Nil" '(:type-check t))
(tl-test-eval tl-variadic-lambda-fixed-and-rest
              "(define (f a b . rest) (Cons a (Cons b rest))) (f 1 2 3 4)"
              "(Cons 1 (Cons 2 (Cons 3 (Cons 4 Nil))))" '(:type-check t))
(tl-test-eval tl-variadic-lambda-exact-fixed
              "(define (f a b . rest) (Cons a (Cons b rest))) (f 1 2)"
              "(Cons 1 (Cons 2 Nil))" '(:type-check t))
(tl-test-eval tl-variadic-lambda-clauses
              (concat "(define (f True . r) (Cons 1 r))"
                      " (define (f False . r) (Cons 2 r))"
                      " (f False 9 8)")
              "(Cons 2 (Cons 9 (Cons 8 Nil)))" '(:type-check t))
(tl-test-eval tl-variadic-lambda-partial-then-rest
              "(define (f a b . r) (Cons a (Cons b r))) ((f 1) 2 3)"
              "(Cons 1 (Cons 2 (Cons 3 Nil)))" '(:type-check t))
(tl-test-eval tl-variadic-lambda-partial-before-fixed
              "(define (f a b . rest) rest) (f 1)"
              "#<partial>" '(:type-check t))
(tl-test-eval tl-variadic-lambda-expr
              "((lambda (a . rest) (Cons a rest)) 1 2 3)"
              "(Cons 1 (Cons 2 (Cons 3 Nil)))" '(:type-check t))
(tl-test-eval tl-variadic-lambda-bare-params
              "((lambda xs xs) 1 2 3)"
              "(Cons 1 (Cons 2 (Cons 3 Nil)))" '(:type-check t))
(tl-test-eval tl-variadic-lambda-explicit-marker
              "(define (f (:rest xs)) xs) (f 1 2)"
              "(Cons 1 (Cons 2 Nil))" '(:type-check t))
(tl-test-eval tl-variadic-lambda-is-a-list
              "(define (total . xs) (foldl + 0 xs)) (total 1 2 3)"
              "6" '(:type-check t))
(tl-test-eval tl-variadic-lambda-exact-fractions
              "(define (sum-rest . xs) (foldl + 0/1 xs)) (sum-rest 1/2 1/3 1/6)"
              "1" '(:type-check t))
(tl-test-eval tl-variadic-lambda-shadowing
              "(define (apply-one f . xs) (f (foldl + 0 xs))) (apply-one (lambda (x) (+ x 1)) 4)"
              "5" '(:type-check t))
(tl-test-eval tl-variadic-lambda-local
              "(let ((f (lambda (a . rest) rest))) (f 0 1 2))"
              "(Cons 1 (Cons 2 Nil))" '(:type-check t))
(tl-test-eval tl-variadic-lambda-returned-not-called
              "(define (g a) (lambda (b . rest) (Cons b rest))) (g 1)"
              "#<closure>" '(:type-check t))
(tl-test-eval tl-variadic-lambda-returned-applied
              "(define (g a) (lambda (b . rest) (Cons b rest))) ((g 1) 2 3)"
              "(Cons 2 (Cons 3 Nil))" '(:type-check t))
(tl-test-eval tl-variadic-lambda-signature
              (concat "(: f (Int -> Int -> (Rest Int) -> Int))\n"
                      "(define (f a b . rest) (+ a b))\n"
                      "(f 1 2)")
              "3" '(:type-check t))
;; The collected tail is homogeneous and its elements are checked at
;; the element type, not merely accepted.
(tl-test-reject tl-variadic-lambda-heterogeneous
  "(define (collect . xs) xs) (collect 1 \"two\")"
  "Cannot apply collect to \"two\"" '(:type-check t))
(tl-test-reject tl-variadic-lambda-signature-element
  (concat "(: collect ((Rest Int) -> (List Int)))\n"
          "(define (collect . xs) xs)\n"
          "(collect 1 \"two\")")
  "Cannot apply collect to \"two\"" '(:type-check t))
(ert-deftest tl-variadic-lambda-dotted-data ()
  "An IR-generated dotted parameter list normalises like source syntax."
  (should (equal (tl-params-normalize (cons 'a (cons 'b 'rest)))
                 '(a b (:rest rest))))
  ;; The empty parameter list is nullary, not a bare rest symbol.
  (should (null (tl-params-normalize nil)))
  (should (null (tl-params-normalize '()))))

;;; The aldor--.hs skeleton: six mutually recursive trees

;; `~/aldor--.hs' is the Haskell sketch of an Aldor interpreter's AST:
;; FB, DefTable, DTE, Expr, Value and Type refer to one another in a
;; cycle, `Value' carries closures as data, and the evaluator does
;; integer arithmetic over all of it.  The prelude is the base library
;; that port must stand on, so the transcription is the capability
;; pin -- symbolic half first, the interpreter's arithmetic in the
;; last two.  The declarations keep the .hs file's own order, which is
;; the part that must not be reordered: every tree mentions a partner
;; the reader has not reached yet.  `QName = [String]' is spelled
;; `(List String)', and the `DefTable' constructor keeps its
;; datatype's own name exactly as the Haskell declaration has it.

(defconst tl-prelude--aldor-hs-datatypes
  "(datatype DefTable (DefTable (List DTE) (List (List String))))
(datatype DTE (DTE String FB Expr))
(datatype FB
  (SimpleFB Expr)
  (NestedFB DefTable FB)
  (FParamFB DTE)
  (VoidFB))
(datatype Expr
  (Literal Value)
  (Identifier (List String))
  (AndList (List FB))
  (OrList (List FB))
  (IfThenElse FB FB FB)
  (FunctionCall FB (List FB))
  (RecordCtor (List FB))
  (UnionCtor Expr FB)
  (UnionCase FB Expr)
  (RestrictType FB FB)
  (ConvertTo FB FB)
  (Add1 FB)
  (Add2 FB FB)
  (With1 FB)
  (With2 FB FB)
  (VoidExpr))
(datatype Value
  (TypeVal Type)
  (BooleanVal Bool)
  (IntegerVal Int)
  (FloatVal DoubleFloat)
  (StringVal String)
  (LambdaVal Type FB)
  (BuiltInOp String Type (-> (List Value) Value))
  (RecordVal (List Value))
  (UnionVal Expr Value)
  (ADT_Val Type Value)
  (TrivVal))
(datatype Type
  (TrivT) (ExitT) (TypeT) (BooleanT) (IntegerT) (FloatT) (StringT)
  (FunctionT (List FB) FB)
  (BuiltInT (List Type) Type)
  (RecordT (List FB))
  (UnionT (List FB))
  (ADT FB DefTable)
  (CategoryT DefTable))"
  "The six data declarations of ~/aldor--.hs, in the file's own order.")

(tl-test-eval tl-prelude-aldor-hs-declare-and-build
  (concat tl-prelude--aldor-hs-datatypes "
           (Literal (TypeVal IntegerT))")
  "(Literal (TypeVal IntegerT))" '(:type-check t))

(tl-test-eval tl-prelude-aldor-hs-nested-match
  (concat tl-prelude--aldor-hs-datatypes "
           (define (int-of (Literal (IntegerVal n))) n)
           (int-of (Literal (IntegerVal 42)))")
  "42" '(:type-check t))

(tl-test-eval tl-prelude-aldor-hs-closure-field
  (concat tl-prelude--aldor-hs-datatypes "
           (define (sum-ints Nil) 0)
           (define (sum-ints (Cons v vs)) (sum-one v (sum-ints vs)))
           (define (sum-one (IntegerVal n) m) (+ n m))
           (define plus-op
             (BuiltInOp \"+\" IntegerT (lambda (args) (IntegerVal (sum-ints args)))))
           (define (call-op (BuiltInOp name ty f) args) (f args))
           (call-op plus-op (list (IntegerVal 1) (IntegerVal 2) (IntegerVal 3)))")
  "(IntegerVal 6)" '(:type-check t))

(tl-test-eval tl-prelude-aldor-hs-evaluator-adds
  (concat tl-prelude--aldor-hs-datatypes "
           (define (value-add (IntegerVal a) (IntegerVal b)) (IntegerVal (+ a b)))
           (value-add (IntegerVal 3) (IntegerVal 4))")
  "(IntegerVal 7)" '(:type-check t))

(tl-test-eval tl-prelude-aldor-hs-evaluator-quotes
  (concat tl-prelude--aldor-hs-datatypes "
           (define (value-quo (IntegerVal a) (IntegerVal b)) (IntegerVal (quo a b)))
           (value-quo (IntegerVal 7) (IntegerVal 2))")
  "(IntegerVal 3)" '(:type-check t))

;;; do-notation and monad sequencing

(tl-test-eval tl-do-two-bind-do "(do (x <- (Just 1)) (y <- (Just 2)) (return (+ x y)))" "(Just 3)" '(:elaborate t))
(tl-test-eval tl-do-single-bind-do "(do (x <- (Just 1)) (return x))" "(Just 1)" '(:elaborate t))
(tl-test-eval tl-do-maybe-failure "(do (x <- (Just 1)) (y <- Nothing) (return (+ x y)))" "Nothing" '(:elaborate t))
(tl-test-eval tl-do-list-do "(do (x <- (Cons 1 (Cons 2 Nil))) (return (* x 10)))" "(Cons 10 (Cons 20 Nil))" '(:elaborate t))
(tl-test-eval tl-do-three-bind-do "(do (x <- (Just 1)) (y <- (Just 2)) (z <- (Just 3)) (return (+ (+ x y) z)))" "(Just 6)" '(:elaborate t))
(tl-test-eval tl-do-nested-do-in-lambda "(define (twice m) (do (x <- m) (y <- m) (return (Pair x y)))) (twice (Just 1))" "(Just (Pair 1 1))" '(:elaborate t))
;; The last statement is the block's result whether or not it is a
;; `(return …)', and a block may hold a single bare action.
(tl-test-eval tl-do-bare-final-action
  "(do (x <- (Just 1)) (Just (+ x 1)))" "(Just 2)" '(:elaborate t))
(tl-test-eval tl-do-bare-single-action
  "(do (Just 1))" "(Just 1)" '(:elaborate t))
(tl-test-eval tl-do-bare-nothing
  "(do Nothing)" "Nothing" '(:elaborate t))
(tl-test-eval tl-do-explicit-dict-bare-final
  "(do MaybeDict (x <- (Just 1)) (Just (+ x 1)))" "(Just 2)")
(tl-test-eval tl-do-explicit-dict-mixed-value-types
  "(do MaybeDict (x <- (Just 1)) (y <- (Just \"s\")) (return (Pair x y)))"
  "(Just (Pair 1 s))")
;; A nested `do' is desugared before elaboration at every depth, not just
;; at top level.
(tl-test-eval tl-do-nested-do-inside-do
  "(do (x <- (Just 1)) (Just (do (y <- (Just x)) (Just (+ y 1)))))"
  "(Just (Just 2))" '(:elaborate t))
(tl-test-eval tl-do-nested-do-inside-lambda
  "(fmap (lambda (x) (do (y <- (Just x)) (Just (+ y 1)))) (Just 1))"
  "(Just (Just 2))" '(:elaborate t))
(tl-test-reject tl-do-needs-a-statement
  "(do)" "do requires at least one statement")
(tl-test-reject tl-do-cannot-end-with-a-binding
  "(do (x <- (Just 1)))" "do cannot end with a binding")
(tl-test-eval tl-do-fmap "(fmap (lambda (x) (+ x 1)) (Just 4))" "(Just 5)" '(:elaborate t))
(tl-test-eval tl-do-num-add "(num-add 1 2)" "3" '(:elaborate t))

;;; Ordinary let: pattern bindings

;; The ordinary `let' reads a binding's left-hand side as a pattern, just
;; as a `lambda' parameter or a `define' clause does.  A plain name keeps
;; let-polymorphism under the value restriction; a compound pattern binds
;; its variables monomorphically, like the lambda parameters the evaluator
;; lowers it to.

(tl-test-eval tl-let-pattern-pair
  "(let (((Pair a b) (Pair 1 2))) (Pair b a))"
  "(Pair 2 1)" '(:type-check t :elaborate t))
(tl-test-eval tl-let-pattern-constructor
  "(let (((Just x) (Just 1))) (+ x 1))"
  "2" '(:type-check t :elaborate t))
(tl-test-eval tl-let-pattern-two-bindings
  "(let (((Pair a b) (Pair 1 2)) ((Pair c d) (Pair 3 4))) (Pair a c))"
  "(Pair 1 3)" '(:type-check t :elaborate t))
(tl-test-eval tl-let-pattern-discard
  "(let ((_ (Pair 1 2))) 0)"
  "0" '(:type-check t :elaborate t))
(tl-test-eval tl-let-pattern-nullary-constructor
  "(let ((Nothing Nothing)) 0)"
  "0" '(:type-check t :elaborate t))
(tl-test-eval tl-let-pattern-nested
  "(let (((Pair a b) (Pair 1 2))) (let (((Pair c d) (Pair 3 4))) (+ c d)))"
  "7" '(:type-check t :elaborate t))
(tl-test-reject tl-let-pattern-bindings-stay-parallel
  "(let (((Pair a b) (Pair 1 2)) ((Pair c d) (Pair a b))) c)"
  "Unknown symbol" '(:type-check t :elaborate t))
(tl-test-reject tl-let-pattern-must-match
  "(let (((Just x) Nothing)) x)"
  "No matching clause for lambda" nil)

;;; Lux-style monadic let

;; `(let MONAD ((PATTERN EXPR) ...) BODY)' is Lux's monadic let: the monad
;; comes first, the bindings follow, and BODY is itself a computation in
;; MONAD.  Unlike the ordinary `let', whose bindings are parallel, each
;; EXPR here is inside the continuations of the bindings before it.  A
;; binding's PATTERN destructures the value the action produced, exactly
;; as a `lambda' parameter does.

(tl-test-eval tl-monad-let-two-binds
  "(let MaybeDict ((x (Just 1)) (y (Just 2))) (monad-return MaybeDict (+ x y)))"
  "(Just 3)" '(:elaborate t))
(tl-test-eval tl-monad-let-maybe-failure
  "(let MaybeDict ((x (Just 1)) (y Nothing)) (monad-return MaybeDict (+ x y)))"
  "Nothing" '(:elaborate t))
(tl-test-eval tl-monad-let-list
  "(let ListDict ((x (Cons 1 (Cons 2 Nil))) (y (Cons 10 (Cons 20 Nil)))) (monad-return ListDict (+ x y)))"
  "(Cons 11 (Cons 21 (Cons 12 (Cons 22 Nil))))" '(:elaborate t))
(tl-test-eval tl-monad-let-discard
  "(let MaybeDict ((_ (Just 1)) (x (Just 2))) (monad-return MaybeDict x))"
  "(Just 2)" '(:elaborate t))
(tl-test-eval tl-monad-let-body-is-monadic
  "(let MaybeDict ((x (Just 1))) (Just (+ x 1)))"
  "(Just 2)" '(:elaborate t))
(tl-test-eval tl-monad-let-empty-bindings
  "(let MaybeDict () (Just 1))"
  "(Just 1)" '(:elaborate t))
(tl-test-eval tl-monad-let-empty-ordinary-let-stays-ordinary
  "(let () (+ 1 2))"
  "3" '(:type-check t :elaborate t))
(tl-test-eval tl-monad-let-sequential
  "(let MaybeDict ((x (Just 1)) (y (Just (+ x 1)))) (monad-return MaybeDict y))"
  "(Just 2)" '(:type-check t :elaborate t))
(tl-test-eval tl-monad-let-mixed-value-types
  "(let MaybeDict ((x (Just 1)) (y (Just \"s\"))) (monad-return MaybeDict y))"
  "(Just s)" '(:type-check t :elaborate t))
(tl-test-eval tl-monad-let-mixed-value-types-keeps-both
  "(let MaybeDict ((x (Just 1)) (y (Just \"s\"))) (monad-return MaybeDict (Pair x y)))"
  "(Just (Pair 1 s))" '(:type-check t :elaborate t))
(tl-test-eval tl-monad-let-typechecked
  "(let MaybeDict ((x (Just 1)) (y (Just 2))) (monad-return MaybeDict (+ x y)))"
  "(Just 3)" '(:type-check t :elaborate t))
(tl-test-eval tl-monad-let-nested
  "(let MaybeDict ((x (let MaybeDict ((y (Just 1))) (Just (+ y 1))))) (monad-return MaybeDict (* x 2)))"
  "(Just 4)" '(:type-check t :elaborate t))
(tl-test-eval tl-monad-let-inside-do
  "(do (a <- (let MaybeDict ((x (Just 2))) (Just (* x 10)))) (return (+ a 1)))"
  "(Just 21)" '(:type-check t :elaborate t))
(tl-test-eval tl-monad-let-state
  "((run-state (let StateDict ((x (state-get))) (state-return (+ x 1)))) 41)"
  "(Pair 42 41)" '(:type-check t :elaborate t))
(tl-test-sub tl-monad-let-in-define
  "(define (calc n)
     (let MaybeDict ((x (Just n)) (y (Just (+ x 1))))
       (monad-return MaybeDict y)))"
  "(calc 4)" "(Just 5)" '(:type-check t :elaborate t))
(tl-test-reject tl-monad-let-mixed-monads
  "(let MaybeDict ((x (Cons 1 Nil))) (monad-return MaybeDict x))"
  "Cannot apply monad-fmap" '(:type-check t))
(tl-test-reject tl-monad-let-body-must-be-monadic
  "(let MaybeDict ((x (Just 1))) (+ x 1))"
  "Cannot apply monad-conjoint" '(:type-check t))
(tl-test-reject tl-monad-let-later-name-not-visible
  "(let MaybeDict ((x (Just (+ y 1))) (y (Just 2))) (monad-return MaybeDict x))"
  "Unknown symbol" '(:type-check t :elaborate t))
(tl-test-reject tl-monad-let-needs-binding-list
  "(let MaybeDict x (Just 1))"
  "monadic let requires a binding list" nil)
(tl-test-reject tl-monad-let-bad-binding
  "(let MaybeDict ((x 1 2)) (Just 1))"
  "Invalid monadic let binding" nil)
(tl-test-eval tl-monad-let-pattern-binding
  "(let MaybeDict (((Pair a b) (Just (Pair 1 2)))) (monad-return MaybeDict b))"
  "(Just 2)" '(:type-check t :elaborate t))
(tl-test-reject tl-monad-let-pattern-binding-must-match
  "(let MaybeDict (((Just x) (Just 1))) (monad-return MaybeDict x))"
  "Cannot apply monad-fmap" '(:type-check t))
(tl-test-reject tl-monad-let-needs-body
  "(let MaybeDict ((x (Just 1))))"
  "monadic let requires a body" nil)

;;; Lux's other monadic verbs

(tl-test-eval tl-monad-if-true
  "(monad-if MaybeDict (Just True) (Just 1) (Just 2))"
  "(Just 1)" '(:type-check t :elaborate t))
(tl-test-eval tl-monad-if-false
  "(monad-if MaybeDict (Just False) (Just 1) (Just 2))"
  "(Just 2)" '(:type-check t :elaborate t))
(tl-test-eval tl-monad-if-failure
  "(monad-if MaybeDict Nothing (Just 1) (Just 2))"
  "Nothing" '(:type-check t :elaborate t))
(tl-test-eval tl-monad-deferred-keeps-first
  "(monad-deferred MaybeDict (Just 1) (Just 2))"
  "(Just 1)" '(:type-check t :elaborate t))
(tl-test-eval tl-monad-deferred-runs-second
  "(monad-deferred MaybeDict (Just 1) Nothing)"
  "Nothing" '(:type-check t :elaborate t))
(tl-test-eval tl-monad-deferred-mixed-value-types
  "(monad-deferred MaybeDict (Just 1) (Just \"s\"))"
  "(Just 1)" '(:type-check t :elaborate t))
(tl-test-eval tl-monad-and-pairs
  "(monad-and MaybeDict (Just 1) (Just 2))"
  "(Just (Pair 1 2))" '(:type-check t :elaborate t))
(tl-test-eval tl-monad-and-failure
  "(monad-and MaybeDict (Just 1) Nothing)"
  "Nothing" '(:type-check t :elaborate t))
(tl-test-eval tl-monad-and-mixed-value-types
  "(monad-and MaybeDict (Just 1) (Just \"s\"))"
  "(Just (Pair 1 s))" '(:type-check t :elaborate t))
(tl-test-eval tl-monad-when-runs-action
  "(monad-when MaybeDict (Just True) (Just \"s\"))"
  "(Just Unit)" '(:type-check t :elaborate t))
(tl-test-eval tl-monad-when-false-skips-action
  "(monad-when MaybeDict (Just False) Nothing)"
  "(Just Unit)" '(:type-check t :elaborate t))
(tl-test-eval tl-monad-when-test-fails
  "(monad-when MaybeDict Nothing (Just \"s\"))"
  "Nothing" '(:type-check t :elaborate t))
(tl-test-eval tl-monad-then-composes
  "((monad-then MaybeDict (lambda (x) (Just (+ x 1)))) (Just 1))"
  "(Just 2)" '(:type-check t :elaborate t))

;;; load: loading .tls definitions from a program

;; `load' reads a `.tls' file and evaluates its forms into the running
;; environment.  The evaluator already resolves a call head through the
;; environment at the moment the call is applied, so definitions that
;; arrive mid-run are visible to whatever runs next -- checker included:
;; a later form of the same submission is typechecked against the names
;; the loaded file declared.

(defun tl-test--tls-file (content)
  "Write CONTENT to a fresh temporary `.tls' file and return its name."
  (let ((file (make-temp-file "tl-load-test" nil ".tls")))
    (with-temp-file file (insert content))
    file))

(ert-deftest tl-load-defines-a-function ()
  "A loaded definition answers calls made after the load runs."
  (let ((file (tl-test--tls-file "(define (lib-double n) (* n 2))")))
    (should (equal (tl-test--render
                    (format "(seq (load %S) (lib-double 21))" file) nil)
                   "42"))))

(ert-deftest tl-load-runs-a-top-level-do ()
  "A `.tls' file may run a type-directed `do' block at top level.
The `.tls' loader defines a `do' macro for exactly this: the block's
`<-' and `return' spelling is term-lisp syntax, not an elisp call, so
without the macro `load' would report `do' as a void function."
  (let ((file (tl-test--tls-file
               (concat "(do (x <- (Just 1)) (return (+ x 1)))\n"
                       "(define (lib-answer) 42)"))))
    (should (equal (tl-test--render
                    (format "(seq (load %S) (lib-answer))" file) nil)
                   "42"))))

(ert-deftest tl-load-runs-a-top-level-do-with-dict ()
  "A `.tls' file may run an explicit-dictionary `do' block at top level."
  (let ((file (tl-test--tls-file
               (concat "(do MaybeDict (x <- (Just 1)) (return (+ x 1)))\n"
                       "(define (lib-answer) 42)"))))
    (should (equal (tl-test--render
                    (format "(seq (load %S) (lib-answer))" file) nil)
                   "42"))))

(ert-deftest tl-load-runs-a-top-level-monadic-let ()
  "A `.tls' file may run a monadic `let' at top level.
The term-lisp `load' builtin parses the file as term-lisp forms, so the
monadic spelling is just the language's own."
  (let ((file (tl-test--tls-file
               (concat "(let MaybeDict ((x (Just 1))) (monad-return MaybeDict (+ x 1)))\n"
                       "(define (lib-answer) 42)"))))
    (should (equal (tl-test--render
                    (format "(seq (load %S) (lib-answer))" file) nil)
                   "42"))))

(ert-deftest tl-load-runs-a-top-level-pattern-let ()
  "A `.tls' file may destructure with an ordinary `let' at top level.
The reader sees the binding pattern directly, so this works through the
`load' builtin and, below, through the `termlisp-load' entry point."
  (let ((file (tl-test--tls-file
               (concat "(let (((Pair a b) (Pair 1 2))) (Pair b a))\n"
                       "(define (lib-answer) 42)"))))
    (should (equal (tl-test--render
                    (format "(seq (load %S) (lib-answer))" file) nil)
                   "42"))))

(ert-deftest tl-load-entry-runs-a-top-level-pattern-let ()
  "The `termlisp-load' entry point also runs a top-level pattern `let'.
Both entry points read the file with the term-lisp reader, so a binding
whose left side is a compound pattern needs no special routing."
  (let* ((file (tl-test--tls-file
                (concat "(let (((Pair a b) (Pair 1 2))) (Pair b a))\n"
                        "(define (lib-answer) 42)")))
         (env (termlisp-load-prelude
               (termlisp-make-env '(:type-check t :elaborate t)))))
    (termlisp-load file env)
    (should (equal (termlisp-value->string (termlisp-eval "(lib-answer)" env))
                   "42"))))

(ert-deftest tl-load-entry-runs-a-top-level-monadic-let ()
  "The `termlisp-load' entry point also runs a top-level monadic `let'.
A `.tls' file is term-lisp source all the way down: `let' is not read as
an Emacs Lisp special form here, so the monadic spelling is just the
language's own."
  (let* ((file (tl-test--tls-file
                (concat "(let MaybeDict ((x (Just 1))) (monad-return MaybeDict (+ x 1)))\n"
                        "(define (lib-answer) 42)")))
         (env (termlisp-load-prelude
               (termlisp-make-env '(:type-check t :elaborate t)))))
    (termlisp-load file env)
    (should (equal (termlisp-value->string (termlisp-eval "(lib-answer)" env))
                   "42"))))

(ert-deftest tl-load-visible-to-later-typechecked-forms ()
  "A submission's later forms typecheck against the loaded definitions."
  (let ((file (tl-test--tls-file "(define (lib-double n) (* n 2))")))
    (should (equal (tl-test--render
                    (format "(load %S)\n(lib-double 21)" file)
                    '(:type-check t))
                   "42"))))

(ert-deftest tl-load-answers-unit ()
  "The load itself renders as the unit value."
  (let ((file (tl-test--tls-file "(define (lib-id x) x)")))
    (should (equal (tl-test--render (format "(load %S)" file) nil)
                   "Unit"))))

(ert-deftest tl-load-relative-path-expands-against-default-directory ()
  "A relative file name resolves against the host's `default-directory'."
  (let* ((dir (make-temp-file "tl-load-test" t))
         (default-directory dir))
    (with-temp-file (expand-file-name "lib.tls" dir)
      (insert "(define (lib-nine) 9)"))
    (should (equal (tl-test--render
                    "(seq (load \"lib.tls\") (lib-nine))" nil)
                   "9"))))

(ert-deftest tl-load-missing-file-errors ()
  "An unreadable file is refused with the name in the message."
  (let ((got (tl-test--render "(load \"/nonexistent/tl-load-no-such.tls\")"
                              nil)))
    (should (string-prefix-p "ERR:" got))
    (should (string-match-p (regexp-quote "cannot read") got))))

(ert-deftest tl-load-non-string-argument-errors ()
  "A non-String argument is a type error naming the builtin."
  (let ((got (tl-test--render "(load 42)" nil)))
    (should (string-prefix-p "ERR:" got))
    (should (string-match-p
             (regexp-quote "load expects a String, got 42") got))))

(ert-deftest tl-load-forward-reference-inside-file ()
  "Inside the loaded file a definition may use a later one."
  (let ((file (tl-test--tls-file
               "(define (lib-a n) (lib-b n))\n(define (lib-b n) (+ n 10))")))
    ;; The use is a later form, not part of the load's own form: a
    ;; submission is checked before it runs, so only a form evaluated
    ;; after the load can name what the load declared.
    (should (equal (tl-test--render
                    (format "(load %S)\n(lib-a 5)" file)
                    '(:type-check t))
                   "15"))))

(ert-deftest tl-load-datatype-reaches-the-checker ()
  "A loaded datatype's constructors are registered for later checking."
  (let ((file (tl-test--tls-file
               "(datatype Color (Red) (Green))\n(define (is-red c) (eq c Red))")))
    (should (equal (tl-test--render
                    (format "(load %S)\n(is-red Red)" file)
                    '(:type-check t))
                   "True"))))

(ert-deftest tl-load-nested-file ()
  "A loaded file may itself load another file."
  (let* ((inner (tl-test--tls-file "(define (lib-inc n) (+ n 1))"))
         (outer (tl-test--tls-file
                 (format "(load %S)\n(define (lib-inc2 n) (lib-inc n))"
                         inner))))
    (should (equal (tl-test--render
                    (format "(seq (load %S) (lib-inc2 41))" outer) nil)
                   "42"))))

(ert-deftest tl-load-parse-error-names-the-file ()
  "A parse error inside the file carries the file's name."
  (let* ((file (tl-test--tls-file "(define (oops"))
         (got (tl-test--render (format "(load %S)" file) nil)))
    (should (string-prefix-p "ERR:" got))
    (should (string-match-p (regexp-quote file) got))))

(ert-deftest tl-load-coverage-queue-waits-for-the-submission ()
  "Loading mid-submission does not flush the submission's coverage queue."
  (let ((file (tl-test--tls-file "(define (lib-id x) x)")))
    (should (equal (tl-test--render
                    (format (concat "(define (spread (Cons x xs)) x)\n"
                                    "(load %S)\n"
                                    "(define (spread Nil) Nil)\n"
                                    "(spread Nil)")
                            file)
                    '(:type-check t :elaborate t :coverage t))
                   "Nil"))))

;;; remove: loading is undoable

;; `remove' restores the snapshot `load' took before its file ran, so
;; every table the load touched -- values, clauses, datatypes, types --
;; goes back at once.  The tests watch names disappear through the
;; checker, because an unchecked unknown head renders as itself rather
;; than signalling: the environment is built with `:type-check t'.

(defun tl-test--load-env ()
  "Return a fresh prelude environment with `:type-check' on."
  (let ((env (termlisp-make-env '(:type-check t))))
    (termlisp-load-prelude env)
    env))

(defun tl-test--eval-render (string env)
  "Evaluate STRING in ENV and render it, or \"ERR:...\" when it signals."
  (condition-case e
      (termlisp-value->string (termlisp-eval string env))
    (error (format "ERR:%s" (error-message-string e)))))

(ert-deftest tl-remove-undoes-a-load ()
  "A removed load's names are unknown again, and removing twice fails."
  (let* ((file (tl-test--tls-file "(define (lib-double n) (* n 2))"))
         (env (tl-test--load-env)))
    (should (equal (tl-test--eval-render (format "(load %S)" file) env)
                   "Unit"))
    (should (equal (tl-test--eval-render "(lib-double 21)" env) "42"))
    (should (equal (tl-test--eval-render (format "(remove %S)" file) env)
                   "Unit"))
    (should (equal (tl-test--eval-render "(lib-double 21)" env)
                   "ERR:Term-lisp type error: \"Unknown symbol: lib-double\""))
    (should (equal (tl-test--eval-render (format "(remove %S)" file) env)
                   (format "ERR:Term-lisp evaluation error: \"remove: %s is not loaded\""
                           (expand-file-name file))))))

(ert-deftest tl-remove-restores-an-extended-clause ()
  "A load that extended a function gives its clauses back on remove."
  (let* ((file (tl-test--tls-file "(define (tag (False)) 2)"))
         (env (tl-test--load-env)))
    (termlisp-eval "(define (tag (True)) 1)" env)
    (should (equal (tl-test--eval-render (format "(load %S)" file) env)
                   "Unit"))
    (should (equal (tl-test--eval-render "(tag False)" env) "2"))
    (should (equal (tl-test--eval-render (format "(remove %S)" file) env)
                   "Unit"))
    (should (equal (tl-test--eval-render "(tag False)" env)
                   "ERR:Term-lisp evaluation error: \"No matching clause for tag\""))
    (should (equal (tl-test--eval-render "(tag True)" env) "1"))))

(ert-deftest tl-remove-restores-a-datatype-extension ()
  "Extending a datatype is undone, and the datatype stays extendable."
  (let* ((file (tl-test--tls-file "(datatype-extension Fruit (Banana))"))
         (env (tl-test--load-env)))
    (termlisp-eval "(datatype open Fruit (Apple))" env)
    (should (equal (tl-test--eval-render (format "(load %S)" file) env)
                   "Unit"))
    (should (equal (tl-test--eval-render "(eq Banana Banana)" env) "True"))
    (should (equal (tl-test--eval-render (format "(remove %S)" file) env)
                   "Unit"))
    (should (equal (tl-test--eval-render "(eq Banana Banana)" env)
                   "ERR:Term-lisp type error: \"Unknown symbol: Banana\""))
    ;; The plist itself was restored, so extending again finds the
    ;; open datatype with its original constructors.
    (should (equal (tl-test--eval-render (format "(load %S)" file) env)
                   "Unit"))
    (should (equal (tl-test--eval-render "(eq Banana Banana)" env) "True"))))

(ert-deftest tl-remove-lifo-loads-of-one-file ()
  "Loading twice and removing once returns to the first load's state."
  (let* ((file (tl-test--tls-file "(define (lib-double n) (* n 2))"))
         (env (tl-test--load-env)))
    (termlisp-eval (format "(load %S)" file) env)
    (termlisp-eval (format "(load %S)" file) env)
    (should (equal (tl-test--eval-render (format "(remove %S)" file) env)
                   "Unit"))
    (should (equal (tl-test--eval-render "(lib-double 2)" env) "4"))
    (should (equal (tl-test--eval-render (format "(remove %S)" file) env)
                   "Unit"))
    (should (equal (tl-test--eval-render "(lib-double 2)" env)
                   "ERR:Term-lisp type error: \"Unknown symbol: lib-double\""))))

(ert-deftest tl-load-failure-installs-nothing ()
  "A load that fails partway leaves the environment exactly as it was."
  (let* ((file (tl-test--tls-file "(define (keep x) x)\n(+ 1 True)"))
         (env (tl-test--load-env)))
    (should (equal (tl-test--eval-render (format "(load %S)" file) env)
                   "ERR:Term-lisp type error: \"Cannot apply + to True\""))
    (should (equal (tl-test--eval-render "(keep 1)" env)
                   "ERR:Term-lisp type error: \"Unknown symbol: keep\""))
    ;; A failed load journals nothing, so there is nothing to remove.
    (should (equal (tl-test--eval-render (format "(remove %S)" file) env)
                   (format "ERR:Term-lisp evaluation error: \"remove: %s is not loaded\""
                           (expand-file-name file))))))

(ert-deftest tl-remove-nested-loads-come-out-with-their-parent ()
  "A nested load is refused by name and disappears with its parent."
  (let* ((dir (make-temp-file "tl-remove-nest" t))
         (inner (expand-file-name "b.tls" dir))
         (outer (expand-file-name "a.tls" dir))
         (env (tl-test--load-env)))
    (with-temp-file inner (insert "(define (lib-b x) x)"))
    (with-temp-file outer
      (insert (format "(load %S)\n(define (lib-a x) x)" inner)))
    (termlisp-eval (format "(load %S)" outer) env)
    (should (equal (tl-test--eval-render "(lib-a (lib-b 1))" env) "1"))
    ;; The child's snapshot is a moment inside the parent's load, so
    ;; naming it points at the parent instead of restoring that moment.
    (should (equal (tl-test--eval-render (format "(remove %S)" inner) env)
                   (format
                    "ERR:Term-lisp evaluation error: \"remove: %s was loaded inside %s; remove that file to undo them both\""
                    inner outer)))
    (should (equal (tl-test--eval-render "(lib-a 1)" env) "1"))
    (should (equal (tl-test--eval-render (format "(remove %S)" outer) env)
                   "Unit"))
    (should (equal (tl-test--eval-render "(lib-a 1)" env)
                   "ERR:Term-lisp type error: \"Unknown symbol: lib-a\""))
    (should (equal (tl-test--eval-render "(lib-b 2)" env)
                   "ERR:Term-lisp type error: \"Unknown symbol: lib-b\""))
    ;; The child's record went out with the parent's record.
    (should (equal (tl-test--eval-render (format "(remove %S)" inner) env)
                   (format "ERR:Term-lisp evaluation error: \"remove: %s is not loaded\""
                           inner)))))

(ert-deftest tl-remove-matches-through-a-symlink ()
  "A remove may spell the loaded file differently than the load did."
  (let* ((file (tl-test--tls-file "(define (lib-s x) x)"))
         (link (concat file "-link.tls"))
         (env (tl-test--load-env)))
    (when (file-exists-p link) (delete-file link))
    (make-symbolic-link file link)
    (termlisp-eval (format "(load %S)" file) env)
    (should (equal (tl-test--eval-render (format "(remove %S)" link) env)
                   "Unit"))
    (should (equal (tl-test--eval-render "(lib-s 1)" env)
                   "ERR:Term-lisp type error: \"Unknown symbol: lib-s\""))))

(ert-deftest tl-remove-a-file-that-was-never-loaded ()
  "Removing an unknown file is an error naming the expansion."
  (let ((env (tl-test--load-env)))
    (should (equal (tl-test--eval-render
                    "(remove \"/nonexistent/tl-remove-no-such.tls\")" env)
                   "ERR:Term-lisp evaluation error: \"remove: /nonexistent/tl-remove-no-such.tls is not loaded\""))))

(ert-deftest tl-load-journal-is-most-recent-first ()
  "The environment's journal lists loads most recent first."
  (let* ((one (tl-test--tls-file "(define (lib-one x) x)"))
         (two (tl-test--tls-file "(define (lib-two x) x)"))
         (env (termlisp-make-env nil)))
    (termlisp-load-prelude env)
    (termlisp-load one env)
    (termlisp-load two env)
    (should (equal (mapcar (lambda (record)
                             (file-name-nondirectory
                              (tl-load-record-file record)))
                           (tl-env-loads env))
                   (list (file-name-nondirectory two)
                         (file-name-nondirectory one)
                         "termlisp-prelude.tls")))))

;;; REPL banner: the welcome line reads the journal

(ert-deftest tl-repl-banner-lists-the-journal ()
  "The banner names the files the environment actually holds."
  (let* ((file (tl-test--tls-file "(define (lib-id x) x)"))
         (env (termlisp-make-env nil)))
    (termlisp-load-prelude env)
    (termlisp-load file env)
    (with-temp-buffer
      (setq-local termlisp-repl--env env)
      (setq-local termlisp-repl--options '(:type-check t))
      (should (string-match-p
               (format "(loaded: termlisp-prelude\\.tls, %s)"
                       (regexp-quote (file-name-nondirectory file)))
               (termlisp-repl--banner))))))

(ert-deftest tl-repl-banner-says-empty ()
  "A banner over an untouched environment says so."
  (with-temp-buffer
    (setq-local termlisp-repl--env (termlisp-make-env nil))
    (setq-local termlisp-repl--options '(:type-check t))
    (should (string-match-p "(empty environment)"
                            (termlisp-repl--banner)))))

(ert-deftest tl-repl-load-files-are-loaded-at-startup ()
  "`termlisp-repl-load-files' is loaded at startup and listed."
  (let* ((file (tl-test--tls-file "(define (lib-id x) x)"))
         (termlisp-repl-load-prelude t)
         (termlisp-repl-load-files (list file)))
    (with-temp-buffer
      (setq-local termlisp-repl--options '(:type-check t))
      (termlisp-repl--reset-env)
      (should (equal (tl-test--eval-render
                      "(lib-id 7)" termlisp-repl--env)
                     "7"))
      (should (string-match-p
               (format "(loaded: termlisp-prelude\\.tls, %s)"
                       (regexp-quote (file-name-nondirectory file)))
               (termlisp-repl--banner))))))

;;; provide/require: libraries have names

;; `provide' stamps a feature name onto the record of the load the
;; file runs inside, and `require' answers from those stamps: the
;; journal the load machinery already keeps is elisp's `features',
;; per environment.  The tests build their own directories and bind
;; `termlisp-load-path' around the evaluations that need the search
;; path; most run in a `:type-check' environment, so the registered
;; schemes are exercised along the way.

(defun tl-test--library-dir (files)
  "Make a temporary directory holding FILES and return its name.
FILES is an alist of (NAME . CONTENT); each entry is written to a
file called NAME."
  (let ((dir (make-temp-file "tl-require" t)))
    (dolist (spec files)
      (with-temp-file (expand-file-name (car spec) dir)
        (insert (cdr spec))))
    dir))

(ert-deftest tl-provide-stamps-the-load-record ()
  "A finished load's record carries the feature its file provided."
  (let* ((file (tl-test--tls-file
                "(define (lib-id x) x)\n(provide \"lib-id\")"))
         (env (tl-test--load-env)))
    (termlisp-eval (format "(load %S)" file) env)
    (should (equal (tl-load-record-features (car (tl-env-loads env)))
                   '("lib-id")))))

(ert-deftest tl-require-loads-through-the-search-path ()
  "A required feature loads the file that provides it, from the load path."
  (let* ((dir (tl-test--library-dir
               '(("geom.tls" . "(define (area x) (* x x))\n(provide \"geom\")"))))
         (termlisp-load-path (list dir))
         (env (tl-test--load-env)))
    (should (equal (tl-test--eval-render "(require \"geom\")" env)
                   "Unit"))
    (should (equal (tl-test--eval-render "(area 6)" env) "36"))))

(ert-deftest tl-require-falls-back-to-default-directory ()
  "With no load path configured, a feature resolves in `default-directory'."
  (let* ((dir (file-name-as-directory (make-temp-file "tl-require" t)))
         (default-directory dir)
         (termlisp-load-path nil)
         (env (tl-test--load-env)))
    (with-temp-file (expand-file-name "here.tls" dir)
      (insert "(define (here-fn) 7)\n(provide \"here\")"))
    (should (equal (tl-test--eval-render "(require \"here\")" env)
                   "Unit"))
    (should (equal (tl-test--eval-render "(here-fn)" env) "7"))))

(ert-deftest tl-require-is-idempotent ()
  "Requiring twice loads once: the journal grows by a single record."
  (let* ((dir (tl-test--library-dir
               '(("twice.tls" . "(define (twice-fn) 1)\n(provide \"twice\")"))))
         (termlisp-load-path (list dir))
         (env (tl-test--load-env))
         (before (length (tl-env-loads env))))
    (should (equal (tl-test--eval-render "(require \"twice\")" env)
                   "Unit"))
    (should (equal (tl-test--eval-render
                    "(seq (require \"twice\") (twice-fn))" env)
                   "1"))
    (should (= (length (tl-env-loads env)) (1+ before)))))

(ert-deftest tl-require-satisfied-by-a-plain-load ()
  "A feature a `load' already brought in answers without the search path."
  (let* ((file (tl-test--tls-file
                "(define (direct-fn) 3)\n(provide \"direct\")"))
         (termlisp-load-path (list "/nonexistent/tl-require-no-such-dir"))
         (env (tl-test--load-env)))
    (termlisp-eval (format "(load %S)" file) env)
    (should (equal (tl-test--eval-render "(require \"direct\")" env)
                   "Unit"))
    (should (equal (tl-test--eval-render "(direct-fn)" env) "3"))))

(ert-deftest tl-provide-outside-a-load-errors ()
  "A feature stamped outside any load is refused."
  (let ((env (tl-test--load-env)))
    (should (equal (tl-test--eval-render "(provide \"loose\")" env)
                   "ERR:Term-lisp evaluation error: \"provide: loose: no load in progress\""))))

(ert-deftest tl-provide-a-second-load-cannot-claim-a-live-feature ()
  "A feature another load holds is an error naming that file."
  (let* ((first (tl-test--tls-file "(define (who-a) 1)\n(provide \"who\")"))
         (second (tl-test--tls-file "(define (who-b) 2)\n(provide \"who\")"))
         (env (tl-test--load-env)))
    (termlisp-eval (format "(load %S)" first) env)
    (should (equal (tl-test--eval-render (format "(load %S)" second) env)
                   (format
                    "ERR:Term-lisp evaluation error: \"provide: who is already provided by %s\""
                    (expand-file-name first))))
    ;; The losing load was rolled back with its transaction...
    (should (equal (tl-test--eval-render "(who-b)" env)
                   "ERR:Term-lisp type error: \"Unknown symbol: who-b\""))
    ;; ...and the winner is untouched.
    (should (equal (tl-test--eval-render "(who-a)" env) "1"))))

(ert-deftest tl-provide-twice-in-one-file-is-a-no-op ()
  "A file may stamp the same feature twice; the record carries it once."
  (let* ((file (tl-test--tls-file
                "(define (idem x) x)\n(provide \"idem\")\n(provide \"idem\")"))
         (env (tl-test--load-env)))
    (should (equal (tl-test--eval-render (format "(load %S)" file) env)
                   "Unit"))
    (should (equal (tl-load-record-features (car (tl-env-loads env)))
                   '("idem")))))

(ert-deftest tl-require-without-a-library-errors ()
  "A name no file provides is an error listing the searched directories."
  (let* ((termlisp-load-path (list "/nonexistent/tl-require-no-such-dir"))
         (env (tl-test--load-env)))
    (should (equal (tl-test--eval-render "(require \"nowhere\")" env)
                   "ERR:Term-lisp evaluation error: \"require: nothing provides nowhere (searched: /nonexistent/tl-require-no-such-dir)\""))))

(ert-deftest tl-require-a-file-that-provides-nothing-errors ()
  "A file that loads without providing the feature is rolled back."
  (let* ((dir (tl-test--library-dir
               '(("mute.tls" . "(define (mute-fn) 5)"))))
         (termlisp-load-path (list dir))
         (env (tl-test--load-env)))
    (should (equal (tl-test--eval-render "(require \"mute\")" env)
                   (format
                    "ERR:Term-lisp evaluation error: \"require: %s loaded without providing mute\""
                    (expand-file-name "mute.tls" dir))))
    (should (equal (tl-test--eval-render "(mute-fn)" env)
                   "ERR:Term-lisp type error: \"Unknown symbol: mute-fn\""))
    ;; The failed require journalled nothing; the prelude is all there is.
    (should (= (length (tl-env-loads env)) 1))))

(ert-deftest tl-require-a-self-requiring-file-errors ()
  "A file requiring the feature it is being loaded for is refused."
  (let* ((dir (tl-test--library-dir
               '(("loop.tls" . "(require \"loop\")\n(define (loop-fn) 9)"))))
         (termlisp-load-path (list dir))
         (env (tl-test--load-env)))
    (should (equal (tl-test--eval-render "(require \"loop\")" env)
                   "ERR:Term-lisp evaluation error: \"require: recursive load of loop\""))
    (should (equal (tl-test--eval-render "(loop-fn)" env)
                   "ERR:Term-lisp type error: \"Unknown symbol: loop-fn\""))
    (should (= (length (tl-env-loads env)) 1))))

(ert-deftest tl-remove-undoes-a-feature ()
  "A library may be removed by the feature it provided."
  (let* ((file (tl-test--tls-file
                "(define (by-name x) x)\n(provide \"by-name\")"))
         (env (tl-test--load-env)))
    (termlisp-eval (format "(load %S)" file) env)
    (should (equal (tl-test--eval-render "(require \"by-name\")" env)
                   "Unit"))
    (should (equal (tl-test--eval-render "(remove \"by-name\")" env)
                   "Unit"))
    (should (equal (tl-test--eval-render "(remove \"by-name\")" env)
                   "ERR:Term-lisp evaluation error: \"remove: by-name is not loaded\""))
    (should (equal (tl-test--eval-render "(by-name 1)" env)
                   "ERR:Term-lisp type error: \"Unknown symbol: by-name\""))))

(ert-deftest tl-remove-a-feature-names-the-enclosing-load-when-nested ()
  "A feature provided inside another load comes out with that load."
  (let* ((dir (tl-test--library-dir
               '(("inner.tls" . "(define (inner-fn x) x)\n(provide \"inner\")")
                 ("outer.tls" . "(require \"inner\")"))))
         (outer (expand-file-name "outer.tls" dir))
         (termlisp-load-path (list dir))
         (env (tl-test--load-env)))
    (termlisp-eval (format "(load %S)" outer) env)
    (should (equal (tl-test--eval-render "(remove \"inner\")" env)
                   (format
                    "ERR:Term-lisp evaluation error: \"remove: inner was loaded inside %s; remove that file to undo them both\""
                    outer)))
    (should (equal (tl-test--eval-render (format "(remove %S)" outer) env)
                   "Unit"))
    (should (equal (tl-test--eval-render "(inner-fn 1)" env)
                   "ERR:Term-lisp type error: \"Unknown symbol: inner-fn\""))))

(ert-deftest tl-repl-banner-prefers-feature-names ()
  "A library that provided a feature is listed by it."
  (let* ((file (tl-test--tls-file
                "(define (lib-id x) x)\n(provide \"geometry\")"))
         (env (termlisp-make-env nil)))
    (termlisp-load-prelude env)
    (termlisp-eval (format "(load %S)" file) env)
    (with-temp-buffer
      (setq-local termlisp-repl--env env)
      (setq-local termlisp-repl--options '(:type-check t))
      (should (string-match-p
               "(loaded: termlisp-prelude\\.tls, geometry)"
               (termlisp-repl--banner))))))

(ert-deftest tl-provide-non-string-argument-errors ()
  "A non-String argument is a type error naming the builtin."
  (let ((got (tl-test--render "(provide 42)" nil)))
    (should (string-prefix-p "ERR:" got))
    (should (string-match-p
             (regexp-quote "provide expects a String, got 42") got))))

(ert-deftest tl-require-non-string-argument-errors ()
  "A non-String argument is a type error naming the builtin."
  (let ((got (tl-test--render "(require 42)" nil)))
    (should (string-prefix-p "ERR:" got))
    (should (string-match-p
             (regexp-quote "require expects a String, got 42") got))))

;;; Examples quoted in the README

(tl-test-eval tl-readme-and-implies-or "(define (and-implies-or (Pair a b)) (Left a)) (and-implies-or (Pair 1 2))" "(Left 1)" '(:type-check t :elaborate t))
(tl-test-eval tl-readme-not-void-is-identity "(: not-void (Void -> Void)) (define (not-void v) v) (not-void Void)" "Void" '(:type-check t :elaborate t))
(tl-test-eval tl-readme-absurd-signals-when-reachable "(absurd Void)" "ERR:absurd: Void has no values, so this call is unreachable" '(:type-check t :elaborate t))
(tl-test-eval tl-readme-either-in-a-signature "(: g (Either Int String)) (define (g) (Right \"ok\")) (g)" "(Right ok)" '(:type-check t :elaborate t))


;;; A class parameter may pin its kind

;; `Functor' never said what its parameter ranges over; every instance
;; decided alone.  A parameter may now carry `(NAME : KIND)', which is
;; how `Functor : (* -> *) -> *' gets said -- and an instance at any
;; other kind is refused at its declaration rather than at the first
;; call that cannot resolve.  A parameter written any way other than
;; `(NAME : KIND)' is a typo, and is now read as one instead of being
;; swallowed as two extra parameters.

(tl-test-eval tl-class-a-higher-kinded-instance-resolves
  "(datatype ToyDict (ToyDict tof))
   (define (tof (ToyDict impl) x) (impl x))
   (class Toy ((f : (-> * *))) nil (tof (-> (f Int) Int)))
   (define ToyMaybeDict (ToyDict (lambda (x) 1)))
   (instance (Toy Maybe) ToyMaybeDict)
   (tof (Just 4))"
  "1" '(:type-check t :elaborate t))

(tl-test-reject tl-class-a-parameter-kind-refuses-a-proper-type-instance
  "(datatype ToyDict (ToyDict tof))
   (class Toy ((f : (-> * *))) nil (tof (-> Int Int)))
   (define ToyIntDict (ToyDict (lambda (x) x)))
   (instance (Toy Int) ToyIntDict)"
  "Kind error: instance of Toy is at a * where a (* -> *) is required"
  '(:type-check t :elaborate t))

(tl-test-reject tl-class-a-bare-parameter-annotation-is-refused
  "(class Toy (f : (-> * *)) nil (tof (-> Int Int)))"
  "Malformed parameter (-> * *) in class Toy; write it as (NAME : KIND)"
  '(:type-check t :elaborate t))

;;; The categorical tower: Monoid, Foldable, Traversable, lift-a2

;; Monoid: the identity rides in the record, so every verb takes the
;; dictionary explicitly and nothing needs elaboration.
(tl-test-eval tl-prelude-mempty-int "(mempty MonoidIntDict)" "0")
(tl-test-eval tl-prelude-mempty-list "(mempty MonoidListDict)" "Nil")
(tl-test-eval tl-prelude-mempty-string "(mempty MonoidStringDict)" "")
(tl-test-eval tl-prelude-mappend-int "(mappend MonoidIntDict 3 4)" "7")
(tl-test-eval tl-prelude-mappend-string "(mappend MonoidStringDict \"ab\" \"cd\")" "abcd")
(tl-test-eval tl-prelude-mappend-list
  "(mappend MonoidListDict (Cons 1 Nil) (Cons 2 Nil))" "(Cons 1 (Cons 2 Nil))")
(tl-test-eval tl-prelude-mconcat-int
  "(mconcat MonoidIntDict (Cons 1 (Cons 2 (Cons 3 Nil))))" "6")
(tl-test-eval tl-prelude-mconcat-list
  "(mconcat MonoidListDict (Cons (Cons 1 Nil) (Cons (Cons 2 Nil) Nil)))"
  "(Cons 1 (Cons 2 Nil))")
(tl-test-eval tl-prelude-mconcat-string
  "(mconcat MonoidStringDict (Cons \"ab\" (Cons \"cd\" Nil)))" "abcd")
(tl-test-eval tl-prelude-endo-composition
  "(run-endo (mappend MonoidEndoDict (Endo (lambda (x) (+ x 1))) (Endo (lambda (x) (* x 2)))) 5)"
  "11")
(tl-test-eval tl-prelude-endo-mempty "(run-endo (mempty MonoidEndoDict) 42)" "42")

;; Foldable: `foldr' is a method now, so its callers need the
;; elaborator to find the dictionary.
(tl-test-eval tl-prelude-foldr-maybe
  "(foldr (lambda (x acc) (+ x acc)) 0 (Just 5))" "5" '(:elaborate t))
(tl-test-eval tl-prelude-foldr-nothing
  "(foldr (lambda (x acc) (+ x acc)) 0 Nothing)" "0" '(:elaborate t))
(tl-test-eval tl-prelude-to-list-maybe "(to-list (Just 5))" "(Cons 5 Nil)" '(:elaborate t))
(tl-test-eval tl-prelude-length-maybe "(length (Just 5))" "1" '(:elaborate t))
(tl-test-eval tl-prelude-length-nil "(length Nil)" "0" '(:elaborate t))
(tl-test-eval tl-prelude-fold-map-int
  "(fold-map MonoidIntDict (lambda (x) (* x 2)) (Cons 1 (Cons 2 Nil)))" "6" '(:elaborate t))
(tl-test-eval tl-prelude-fold-map-list-maybe
  "(fold-map MonoidListDict (lambda (x) (Cons x Nil)) (Just 7))" "(Cons 7 Nil)" '(:elaborate t))
(tl-test-eval tl-prelude-fold-map-endo
  "(run-endo (fold-map MonoidEndoDict (lambda (x) (Endo (lambda (s) (string-append s x)))) (Cons \"a\" (Cons \"b\" Nil))) \"z\")"
  "zba" '(:elaborate t))

;; Traversable: the traversable dict matches the container, the
;; effect dict the computation it walks into.
(tl-test-eval tl-prelude-traverse-list-maybe
  "(traverse TraversableListDict ApplicativeMaybeDict (lambda (x) (Just (+ x 1))) (Cons 1 (Cons 2 Nil)))"
  "(Just (Cons 2 (Cons 3 Nil)))")
(tl-test-eval tl-prelude-traverse-list-maybe-short-circuit
  "(traverse TraversableListDict ApplicativeMaybeDict (lambda (x) (if (= x 2) Nothing (Just x))) (Cons 1 (Cons 2 Nil)))"
  "Nothing")
(tl-test-eval tl-prelude-traverse-list-list
  "(traverse TraversableListDict ApplicativeListDict (lambda (x) (Cons x (Cons (* x 10) Nil))) (Cons 1 (Cons 2 Nil)))"
  "(Cons (Cons 1 (Cons 2 Nil)) (Cons (Cons 1 (Cons 20 Nil)) (Cons (Cons 10 (Cons 2 Nil)) (Cons (Cons 10 (Cons 20 Nil)) Nil))))")
(tl-test-eval tl-prelude-traverse-maybe-just
  "(traverse TraversableMaybeDict ApplicativeMaybeDict (lambda (x) (Just x)) (Just 5))"
  "(Just (Just 5))")
(tl-test-eval tl-prelude-traverse-maybe-nothing
  "(traverse TraversableMaybeDict ApplicativeMaybeDict (lambda (x) (Just x)) Nothing)"
  "(Just Nothing)")
(tl-test-eval tl-prelude-sequence-a
  "(sequence-a TraversableListDict ApplicativeMaybeDict (Cons (Just 1) (Cons (Just 2) Nil)))"
  "(Just (Cons 1 (Cons 2 Nil)))")
(tl-test-eval tl-prelude-mapm-maybe-just
  "(mapm TraversableMaybeDict MaybeDict (lambda (x) (Just (+ x 1))) (Just 5))"
  "(Just (Just 6))")
(tl-test-eval tl-prelude-mapm-maybe-nothing
  "(mapm TraversableMaybeDict MaybeDict (lambda (x) (Just (+ x 1))) Nothing)"
  "(Just Nothing)")
(tl-test-eval tl-prelude-mapm-list
  "(mapm TraversableListDict MaybeDict (lambda (x) (Just (+ x 1))) (Cons 1 (Cons 2 Nil)))"
  "(Just (Cons 2 (Cons 3 Nil)))")
(tl-test-eval tl-prelude-sequence
  "(sequence TraversableListDict MaybeDict (Cons (Just 1) (Cons (Just 2) Nil)))"
  "(Just (Cons 1 (Cons 2 Nil)))")
(tl-test-eval tl-prelude-sequence-short-circuit
  "(sequence TraversableListDict MaybeDict (Cons (Just 1) (Cons Nothing Nil)))"
  "Nothing")

;; lift-a2: the Applicative method, elaborated for the dict-shaped
;; instances and called through its implementation where the
;; arguments are functions the elaborator's unifier cannot place.
(tl-test-eval tl-prelude-lift-a2-maybe
  "(lift-a2 (lambda (x y) (+ x y)) (Just 1) (Just 2))" "(Just 3)" '(:elaborate t))
(tl-test-eval tl-prelude-lift-a2-maybe-nothing
  "(lift-a2 (lambda (x y) (+ x y)) (Just 1) Nothing)" "Nothing" '(:elaborate t))
(tl-test-eval tl-prelude-lift-a2-list
  "(lift-a2 (lambda (x y) (Cons x (Cons y Nil))) (Cons 1 Nil) (Cons 2 Nil))"
  "(Cons (Cons 1 (Cons 2 Nil)) Nil)" '(:elaborate t))
(tl-test-eval tl-prelude-state-lift-a2-explicit
  "((state-lift-a2 (lambda (x y) (+ x y)) (state-return 1) (state-return 2)) 0)"
  "(Pair 3 0)")
(tl-test-eval tl-prelude-state-lift-a2-thread
  "((state-lift-a2 (lambda (x y) (+ x y)) (state-return 1) (state-get)) 7)"
  "(Pair 8 7)")
(tl-test-eval tl-prelude-reader-lift-a2-explicit
  "((reader-lift-a2 (lambda (x y) (+ x y)) (reader-return 1) (reader-return 2)) 5)"
  "3")

;; Reader verbs.
(tl-test-eval tl-prelude-asks "((asks (lambda (r) (+ r 1))) 5)" "6")
(tl-test-eval tl-prelude-local-asks
  "((local (lambda (r) (* r 10)) (asks (lambda (x) (+ x 1)))) 5)" "51")

;; The same tower with the default options: the explicit-dictionary
;; verbs work, the elaborated ones name the method they miss.
(tl-test-eval tl-prelude-tower-mappend-default "(mappend MonoidIntDict 3 4)" "7")
(tl-test-eval tl-prelude-tower-mconcat-default
  "(mconcat MonoidIntDict (Cons 1 (Cons 2 Nil)))" "3")
(tl-test-eval tl-prelude-tower-foldr-explicit-dict
  "(foldr FoldableListDict (lambda (x acc) (+ x acc)) 0 (Cons 1 (Cons 2 Nil)))" "3")
(tl-test-eval tl-prelude-tower-traverse-explicit-dicts
  "(traverse TraversableListDict ApplicativeMaybeDict (lambda (x) (Just x)) (Cons 1 Nil))"
  "(Just (Cons 1 Nil))")
(tl-test-eval tl-prelude-tower-asks-default "((asks (lambda (r) (+ r 1))) 5)" "6")

;; The walls: a non-dictionary where one belongs, and the methods
;; that need the elaborator's insertion.
(tl-test-reject tl-prelude-mappend-rejects-a-non-dictionary
  "(mappend Nil 1)" "Cannot apply mappend to Nil" '(:elaborate t))
(tl-test-reject tl-prelude-foldr-rejects-mismatched-element-types
  "(foldr (lambda (x acc) x) 0 (Just \"s\"))" "Cannot apply foldr" '(:elaborate t))
(tl-test-reject tl-prelude-length-rejects-a-non-container
  "(length \"abc\")" "Cannot apply length to" '(:elaborate t))

;;; Application: partial and surplus arguments

(tl-test-eval tl-app-lambda-under-is-pending
  "((lambda (x y) (Cons x y)) 1)" "#<partial>")
(tl-test-eval tl-app-lambda-under-typechecked
  "((lambda (x y) (Cons x y)) 1)" "#<partial>" '(:type-check t))
(tl-test-eval tl-app-lambda-under-completes
  "(((lambda (x y) (Cons x y)) 1) (Cons 2 Nil))" "(Cons 1 (Cons 2 Nil))")
(tl-test-eval tl-app-lambda-under-arithmetic
  "(((lambda (x y) (+ x y)) 1) 2)" "3")
(tl-test-eval tl-app-pending-then-two-more
  "(((lambda (x y z) (list x y z)) 1) 2 3)" "(Cons 1 (Cons 2 (Cons 3 Nil)))")
(tl-test-eval tl-app-nested-lambda-flat
  "((lambda (x) (lambda (y) (Cons x y))) 1 (Cons 2 Nil))" "(Cons 1 (Cons 2 Nil))")
(tl-test-eval tl-app-exact-lambda-is-unchanged
  "((lambda (x y) (Cons x y)) 1 (Cons 2 Nil))" "(Cons 1 (Cons 2 Nil))")
(tl-test-eval tl-app-zero-arg-lambda-is-unchanged "((lambda () 1))" "1")
(tl-test-reject tl-app-surplus-onto-a-value
  "((lambda (x) x) 1 2)" "Not a function")
(tl-test-eval tl-app-partial-inside-data
  "(Cons ((lambda (x y) (Cons x y)) 1) Nil)" "(Cons #<partial> Nil)")
(tl-test-eval tl-app-prelude-clause-under
  "((map-list (lambda (x) (+ x 1))) (Cons 1 Nil))" "(Cons 2 Nil)")
(tl-test-eval tl-app-state-get-flat "(state-get 5)" "(Pair 5 5)")
(tl-test-sub tl-app-named-under-completes
  "(define (add2 x y) (+ x y))" "((add2 1) 2)" "3")
(tl-test-sub tl-app-named-under-pending
  "(define (add2 x y) (+ x y))" "(add2 1)" "#<partial>")
(tl-test-sub tl-app-named-flat-over
  "(define (adder1 x) (lambda (y) (+ x y)))" "(adder1 1 2)" "3")
(tl-test-sub tl-app-named-clause-flat-over
  "(define (adder1 x) (lambda (y) (+ x y)))" "((adder1 1) 2)" "3")
(tl-test-sub tl-app-named-zero-arity-surplus
  "(define (get5) 5)" "(get5 1)" "ERR:Not a function: 5")
(tl-test-sub tl-app-rest-clause-absorbs-surplus
  "(define (resty x (:list xs)) (Pair x xs))" "(resty 1 2 3)" "(Pair 1 (2 3))")
(tl-test-sub tl-app-rest-clause-exact
  "(define (resty x (:list xs)) (Pair x xs))" "(resty 1)" "(Pair 1 nil)")

;;; Procedure values print by shape

;; A procedure has no useful two-way view: walking it structurally would
;; print the body, the lexical environment and the argument thunks.  Both
;; renderers consult `tl-value-printers', so the REPL and `format "~a"'
;; and `print' all name the shape and stop.

(tl-test-eval tl-print-primitive-repl
              "(seq 1 +)" "#<primitive +>")
(tl-test-eval tl-print-primitive-format
              "(format \"~a\" +)" "#<primitive +>")
(tl-test-eval tl-print-closure-format
              "(format \"~a\" (lambda (x) x))" "#<closure>")
(tl-test-eval tl-print-partial-format
              "(format \"~a\" ((lambda (x y) x) 1))" "#<partial>")
(tl-test-eval tl-print-splice-format
              "(format \"~a\" (splice (list 1 2)))" "#<splice>")
(tl-test-reject tl-print-error-message-is-opaque
                "(string-length (lambda (x) x))"
                "got #<closure>")
(tl-test-reject tl-print-arithmetic-error-is-opaque
                "(+ 1 (lambda (x) x))"
                "got #<closure>")

(ert-deftest tl-print-procedure-writes-only-the-shape ()
  "`print' writes the shape, not the body or the environment."
  (let ((env (termlisp-load-prelude (termlisp-make-env)))
        (out (generate-new-buffer " *tl-print*")))
    (unwind-protect
        (progn
          (let ((standard-output out))
            (termlisp-eval "(print (lambda (x) x))" env))
          (should (equal (with-current-buffer out (buffer-string))
                         "#<closure>\n")))
      (kill-buffer out))))

;;; Procedure equality is identity

;; Structural equality would decide `(eq (lambda (x) x) (lambda (x) x))'
;; by comparing bodies and lexical environments, and a data cons holding
;; a closure would leak the same way.  A procedure compares by identity;
;; data still compares by structure.  A primitive is the one procedure
;; with a canonical object, so `(eq + +)' stays true.

(tl-test-eval tl-eq-closures-are-distinct
              "(eq (lambda (x) x) (lambda (x) x))" "False")
(tl-test-eval tl-eq-closure-is-itself
              "(let ((f (lambda (x) x))) (eq f f))" "True")
(tl-test-eval tl-eq-primitive-is-singleton
              "(eq + +)" "True")
(tl-test-eval tl-eq-primitives-differ
              "(eq + -)" "False")
(tl-test-eval tl-neq-closures-are-distinct
              "(neq (lambda (x) x) (lambda (x) x))" "True")
(tl-test-eval tl-eq-cons-holding-closure-is-distinct
              "(eq (Pair 1 (lambda (x) x)) (Pair 1 (lambda (x) x)))" "False")
(tl-test-sub tl-eq-named-function-is-itself
             "(define (f x) x)" "(eq f f)" "True")
(tl-test-sub tl-eq-named-functions-differ
             "(define (f x) x) (define (g x) x)" "(eq f g)" "False")

;;; Lambda parameters are patterns

;; A lambda reads its parameters exactly as a define reads its clause
;; parameters, so a parameter may destructure its argument.

(tl-test-eval tl-lambda-pattern-just
  "((lambda ((Just x)) (+ x 1)) (Just 2))" "3"
  '(:type-check t :elaborate t))
(tl-test-eval tl-lambda-pattern-pair
  "((lambda ((Pair x y)) (Pair y x)) (Pair 1 2))" "(Pair 2 1)"
  '(:type-check t :elaborate t))
(tl-test-eval tl-lambda-pattern-nullary
  "((lambda (Nothing) 0) Nothing)" "0"
  '(:type-check t :elaborate t))
(tl-test-eval tl-lambda-pattern-nested
  "((lambda ((Pair (Just x) xs)) x) (Pair (Just 1) Nil))" "1"
  '(:type-check t :elaborate t))
(tl-test-eval tl-lambda-pattern-mixed-with-variable
  "(((lambda ((Just x) y) (Pair x y)) (Just 1)) 2)" "(Pair 1 2)"
  '(:type-check t :elaborate t))
(tl-test-eval tl-lambda-pattern-partial
  "((lambda ((Just x) y) (Pair x y)) (Just 1))" "#<partial>"
  '(:type-check t))
(tl-test-reject tl-lambda-pattern-no-match
  "((lambda ((Just x)) x) Nothing)" "No matching clause for lambda"
  '(:type-check t :elaborate t))

;;; Ziplist

(tl-test-eval tl-zip-pure "(ziplist-pure 5)" "(Ziplist (Cons 5 Nil))")
(tl-test-eval tl-zip-fmap
  "(fmap (lambda (x) (+ x 1)) (Ziplist (Cons 1 (Cons 2 Nil))))"
  "(Ziplist (Cons 2 (Cons 3 Nil)))" '(:elaborate t))
(tl-test-eval tl-zip-ap-zips
  "(ap (Ziplist (Cons (lambda (x) (+ x 10)) (Cons (lambda (x) (* x 2)) Nil))) (Ziplist (Cons 1 (Cons 2 Nil))))"
  "(Ziplist (Cons 11 (Cons 4 Nil)))" '(:elaborate t))
(tl-test-eval tl-zip-ap-truncates
  "(ap (Ziplist (Cons (lambda (x) (+ x 10)) Nil)) (Ziplist (Cons 1 (Cons 2 Nil))))"
  "(Ziplist (Cons 11 Nil))" '(:elaborate t))
(tl-test-eval tl-zip-lift-a2
  "(lift-a2 (lambda (x y) (+ x y)) (Ziplist (Cons 1 (Cons 2 Nil))) (Ziplist (Cons 10 (Cons 20 (Cons 30 Nil)))))"
  "(Ziplist (Cons 11 (Cons 22 Nil)))" '(:elaborate t))
(tl-test-eval tl-zip-lift-a2-calls-builtins-once
  "(lift-a2 + (Ziplist (Cons 1 (Cons 2 Nil))) (Ziplist (Cons 10 (Cons 20 Nil))))"
  "(Ziplist (Cons 11 (Cons 22 Nil)))" '(:elaborate t))
(tl-test-eval tl-zip-foldr
  "(foldr (lambda (x acc) (+ x acc)) 0 (Ziplist (Cons 1 (Cons 2 Nil))))"
  "3" '(:elaborate t))
(tl-test-eval tl-zip-length
  "(length (Ziplist (Cons 1 (Cons 2 Nil))))" "2" '(:elaborate t))
(tl-test-eval tl-zip-to-list
  "(to-list (Ziplist (Cons 1 (Cons 2 Nil))))" "(Cons 1 (Cons 2 Nil))" '(:elaborate t))

;;; Ziplist Traversable

(tl-test-eval tl-zip-traverse-maybe
  "(traverse TraversableZiplistDict ApplicativeMaybeDict (lambda (x) (Just (+ x 1))) (Ziplist (Cons 1 (Cons 2 Nil))))"
  "(Just (Ziplist (Cons 2 (Cons 3 Nil))))")
(tl-test-eval tl-zip-traverse-maybe-short-circuit
  "(traverse TraversableZiplistDict ApplicativeMaybeDict (lambda (x) (if (= x 2) Nothing (Just x))) (Ziplist (Cons 1 (Cons 2 Nil))))"
  "Nothing")
(tl-test-eval tl-zip-traverse-list
  "(traverse TraversableZiplistDict ApplicativeListDict (lambda (x) (Cons x (Cons (* x 10) Nil))) (Ziplist (Cons 1 (Cons 2 Nil))))"
  "(Cons (Ziplist (Cons 1 (Cons 2 Nil))) (Cons (Ziplist (Cons 1 (Cons 20 Nil))) (Cons (Ziplist (Cons 10 (Cons 2 Nil))) (Cons (Ziplist (Cons 10 (Cons 20 Nil))) Nil))))")
(tl-test-eval tl-zip-traverse-empty
  "(traverse TraversableZiplistDict ApplicativeMaybeDict (lambda (x) (Just x)) (Ziplist Nil))"
  "(Just (Ziplist Nil))")
(tl-test-eval tl-zip-traverse-through-ziplist-truncates
  "(traverse TraversableZiplistDict ApplicativeZiplistDict (lambda (x) (Ziplist (Cons x (Cons (* x 10) Nil)))) (Ziplist (Cons 1 (Cons 2 Nil))))"
  "(Ziplist (Cons (Ziplist (Cons 1 (Cons 2 Nil))) Nil))")
(tl-test-eval tl-zip-mapm-maybe
  "(mapm TraversableZiplistDict MaybeDict (lambda (x) (Just (+ x 1))) (Ziplist (Cons 1 (Cons 2 Nil))))"
  "(Just (Ziplist (Cons 2 (Cons 3 Nil))))")
(tl-test-eval tl-zip-mapm-maybe-short-circuit
  "(mapm TraversableZiplistDict MaybeDict (lambda (x) (if (= x 2) Nothing (Just x))) (Ziplist (Cons 1 (Cons 2 Nil))))"
  "Nothing")
(tl-test-eval tl-zip-sequence-a
  "(sequence-a TraversableZiplistDict ApplicativeMaybeDict (Ziplist (Cons (Just 1) (Cons (Just 2) Nil))))"
  "(Just (Ziplist (Cons 1 (Cons 2 Nil))))")
(tl-test-eval tl-zip-sequence
  "(sequence TraversableZiplistDict MaybeDict (Ziplist (Cons (Just 1) (Cons (Just 2) Nil))))"
  "(Just (Ziplist (Cons 1 (Cons 2 Nil))))")
(tl-test-eval tl-app-method-waiting-for-its-dictionary
  "(fmap (lambda (x) (+ x 1)) (Ziplist (Cons 1 Nil)))" "#<partial>")

;;; Set: insertion-ordered set theory (ported from ordered-set.el)

;; The set-theory layer of Kisaragi Hiu's ordered-set.el, over a
;; normalized list: deduplicated, first-occurrence-wins, in insertion
;; order.  The order pins follow the source's documented semantics --
;; union keeps the first sequence's order and then the second's new
;; members, intersection and difference follow the first argument,
;; the symmetric difference is the union minus the intersection --
;; and the three relations are the emptiness questions the elisp
;; library answers inline.

(tl-test-eval tl-set-from-list-dedups-keeping-first
  "(set-to-list (set-from-list (list 1 2 1 3 2)))"
  "(Cons 1 (Cons 2 (Cons 3 Nil)))")
(tl-test-eval tl-set-from-list-nothing-is-empty
  "(set-to-list (set-from-list Nil))" "Nil")
(tl-test-eval tl-set-nil-is-the-empty-set
  "(set-to-list set-nil)" "Nil")
;; The list walk behind `set-contains?', pinned on its own now that
;; the list library carries it.
(tl-test-eval tl-list-member-finds-a-present-element
  "(list-member? (list 1 2 3) 2)" "True")
(tl-test-eval tl-list-member-rejects-an-absent-element
  "(list-member? (list 1 2 3) 5)" "False")
(tl-test-eval tl-set-add-appends-in-insertion-order
  "(set-to-list (set-add (set-from-list (list 1 2)) 3))"
  "(Cons 1 (Cons 2 (Cons 3 Nil)))")
(tl-test-eval tl-set-add-of-a-member-changes-nothing
  "(set-to-list (set-add (set-from-list (list 1 2)) 2))"
  "(Cons 1 (Cons 2 Nil))")
(tl-test-eval tl-set-contains-a-member
  "(set-contains? (set-from-list (list 1 2)) 2)" "True")
(tl-test-eval tl-set-contains-a-stranger
  "(set-contains? (set-from-list (list 1 2)) 3)" "False")
(tl-test-eval tl-set-union-first-order-then-new-members
  "(set-to-list (set-union (set-from-list (list 1 2 3)) (set-from-list (list 2 3 4))))"
  "(Cons 1 (Cons 2 (Cons 3 (Cons 4 Nil))))")
(tl-test-eval tl-set-intersection-follows-the-first
  "(set-to-list (set-intersection (set-from-list (list 3 1 2)) (set-from-list (list 2 1))))"
  "(Cons 1 (Cons 2 Nil))")
(tl-test-eval tl-set-difference-follows-the-first
  "(set-to-list (set-difference (set-from-list (list 1 2 3)) (set-from-list (list 2 3 4))))"
  "(Cons 1 Nil)")
(tl-test-eval tl-set-symmetric-difference-unions-then-subtracts
  "(set-to-list (set-symmetric-difference (set-from-list (list 1 2)) (set-from-list (list 2 3 4))))"
  "(Cons 1 (Cons 3 (Cons 4 Nil)))")
(tl-test-eval tl-set-delete-removes-its-element
  "(set-to-list (set-delete (set-from-list (list 1 2 3)) 2))"
  "(Cons 1 (Cons 3 Nil))")
(tl-test-eval tl-set-delete-tolerates-absence
  "(set-to-list (set-delete (set-from-list (list 1 2)) 5))"
  "(Cons 1 (Cons 2 Nil))")
(tl-test-eval tl-set-subset-of-itself-and-larger
  "(subset? (set-from-list (list 1 2)) (set-from-list (list 1 2 3)))" "True")
(tl-test-eval tl-set-subset-rejects-a-stranger
  "(subset? (set-from-list (list 1 4)) (set-from-list (list 1 2 3)))" "False")
(tl-test-eval tl-set-superset-flips-the-question
  "(superset? (set-from-list (list 1 2 3)) (set-from-list (list 1 2)))" "True")
(tl-test-eval tl-set-disjoint-with-nothing-in-common
  "(disjoint? (set-from-list (list 1 2)) (set-from-list (list 3 4)))" "True")
(tl-test-eval tl-set-disjoint-rejects-an-overlap
  "(disjoint? (set-from-list (list 1 2)) (set-from-list (list 2 3)))" "False")
;; Foldable is the one tower registration; like every method call it
;; needs the elaborator to find the dictionary.
(tl-test-eval tl-set-foldable-length
  "(length (set-from-list (list 1 2 1 2 3)))" "3" '(:elaborate t))
(tl-test-eval tl-set-foldable-to-list
  "(to-list (set-from-list (list 3 1 3)))"
  "(Cons 3 (Cons 1 Nil))" '(:elaborate t))
(tl-test-eval tl-set-operations-under-type-check
  "(set-to-list (set-symmetric-difference (set-from-list (list 1 2)) (set-from-list (list 2 3 4))))"
  "(Cons 1 (Cons 3 (Cons 4 Nil)))" '(:type-check t))

;;; Idris2-flavoured syntax: case, sequential let, if-then-else, hints

;; `case' is an expression form, not a macro: its alternatives are
;; patterns.  The two spellings below are the same form; `of' and `=>'
;; are the Idris2 words, and a two-element `(PATTERN BODY)' clause is
;; the plain Lisp spelling.
(tl-test-eval tl-case-maybe-just
  "(case (Just 1) ((Just x) (+ x 1)) (Nothing 0))" "2")
(tl-test-eval tl-case-maybe-nothing
  "(case Nothing ((Just x) (+ x 1)) (Nothing 0))" "0")
(tl-test-eval tl-case-of-and-arrow
  "(case (Just 2) of ((Just x) => (* x 2)) (Nothing => 0))" "4")
(tl-test-eval tl-case-list
  "(case (Cons 1 (Cons 2 Nil)) (Nil 0) ((Cons x xs) x))" "1")
(tl-test-eval tl-case-bool
  "(case False (True \"yes\") (False \"no\"))" "no")
(tl-test-eval tl-case-nested-pattern
  "(case (Pair (Just 3) 4) ((Pair (Just x) y) (+ x y)) ((Pair Nothing y) y))"
  "7")
(tl-test-eval tl-case-literal
  "(case 2 ((:literal 1) \"one\") ((:literal 2) \"two\") (_ \"other\"))"
  "two")
(tl-test-eval tl-case-sees-enclosing-locals
  "(define (f n m) (case m ((Just y) (+ n y)) (Nothing n)))\n(f 10 (Just 5))"
  "15")
(tl-test-eval tl-case-typechecks
  "(case (Just 1) ((Just x) (+ x 1)) (Nothing 0))" "2" '(:type-check t))
(tl-test-eval tl-case-elaborates
  "(case (Just 1) ((Just x) (+ x 1)) (Nothing 0))" "2" '(:elaborate t))
(tl-test-reject tl-case-refuses-mismatched-branches
  "(case (Just 1) ((Just x) x) (Nothing \"s\"))"
  "Case clauses have inconsistent types" '(:type-check t))
(tl-test-reject tl-case-refuses-a-non-exhaustive-match
  "(case Nothing ((Just x) x))" "No matching clause for case")
;; The scrutinee's type is shared by every clause: a generic `Maybe a'
;; cannot be narrowed to `Int' by one clause and still accept a `String'
;; at the call site.
(tl-test-reject tl-case-keeps-the-scrutinee-type
  "(define (f m) (case m ((Just x) x) (Nothing 0)))\n(f (Just \"s\"))"
  "Cannot apply f" '(:type-check t))

;; `let*' is the sequential spelling: each binding sees the ones before
;; it, which is what Idris's `let ... in' means.  The ordinary `let'
;; stays parallel.
(tl-test-eval tl-let-star-sequential
  "(let* ((x 1) (y (+ x 1))) y)" "2")
(tl-test-eval tl-let-star-pattern
  "(let* (((Just x) (Just 2)) (y (+ x 1))) y)" "3")
(tl-test-eval tl-let-star-empty
  "(let* () 5)" "5")
(tl-test-eval tl-let-star-body-sequencing
  "(let* ((x 1)) x (+ x 1))" "2")
(tl-test-eval tl-let-star-under-type-check
  "(let* ((x 1) (y (+ x 1))) y)" "2" '(:type-check t))

(tl-test-eval tl-if-then-else-true "(if-then-else True 1 2)" "1")
(tl-test-eval tl-if-then-else-false "(if-then-else False 1 2)" "2")
(tl-test-eval tl-assert-is-erased "(assert 7)" "7")
(tl-test-eval tl-assert-total-is-erased "(assert_total 8)" "8")
(tl-test-eval tl-assert-smaller-is-erased "(assert_smaller 1 9)" "9")

(provide 'prelude-test)
;;; prelude-test.el ends here
