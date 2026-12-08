;;; termlisp-numeric.el --- Exact arithmetic backend over Calc -*- lexical-binding: t; -*-
;; This file is part of termlisp.
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; The primitive arithmetic in `termlisp-builtins' works on native Elisp
;; numbers, which model Aldor's `Integer'/`DoubleFloat' and the fixed-width
;; machine integers.  Three domains are not representable that way: exact
;; rationals (`Fraction'), complex numbers (`Complex') and arbitrary
;; precision floats (`Float').  This module implements them on top of
;; Emacs Calc:
;;
;;   Fraction  a normalised Calc fraction `(frac NUM DEN)'
;;   Complex   a Calc rectangular complex     `(cplx RE IM)'
;;   Bigfloat  a normalised Calc bigfloat     `(float MANT EXPT)'
;;
;; Native values are handled by the ordinary Elisp operators, so the fast
;; path used by the corpus is untouched; `tl-exact-number-p' tells the two
;; apart.  Calc is an optional dependency, loaded lazily on the first
;; tower operation so that merely loading termlisp stays cheap.
;;
;; Using Calc as a library means carrying none of Calc's session state:
;; every entry point runs inside `tl-calc-pure', which pins the variables
;; a computation would otherwise read (progress chatter, angle mode,
;; exact-vs-float division, symbolic mode, working precision), so a
;; Calc-backed operation is a function of its arguments alone.  Calc's
;; inexact type is the bigfloat -- an Elisp float is not a Calc number --
;; so the bridge in this module moves doubles through their exact finite
;; decimal expansion.
;;
;; The type-directed Aldor lowering (`tl-aldor--exact-op-target') selects
;; these operations for the `Fraction'/`Complex' domains; nothing changes
;; for `Integer'/`DoubleFloat'/machine integers.

;;; Code:

(require 'cl-lib)
(require 'termlisp-base)
(require 'termlisp-builtins)

(declare-function math-add "calc" (a b))
(declare-function math-sub "calc" (a b))
(declare-function math-mul "calc" (a b))
(declare-function math-div "calc" (a b))
(declare-function math-normalize "calc" (a))
(declare-function math-make-float "calc" (m e))
(declare-function math-trunc "calc" (a))
(declare-function math-abs "calc-arith" (a))
(declare-function math-neg "calc" (a))
(declare-function math-floor "calc-misc" (a))
(declare-function math-ceiling "calc-arith" (a))
(declare-function math-round "calc-arith" (a))
(declare-function math-pow "calc-misc" (a b))
(declare-function math-equal "calc-ext" (a b))
(declare-function math-lessp "calc-ext" (a b))

;; Calc options honoured dynamically; declared here so the binds below are
;; dynamic under lexical-binding.
(defvar calc-prefer-frac)
(defvar calc-display-working-message)
(defvar calc-angle-mode)
(defvar calc-symbolic-mode)
(defvar calc-internal-prec)

(defun tl-calc-ensure ()
  "Load Calc and its extensions on first use.  Return non-nil.
`math-lessp' lives in `calc-ext', which Calc loads when the calculator
starts; a library user never starts it."
  (require 'calc)
  (require 'calc-ext))

(defmacro tl-calc-pure (prec &rest body)
  "Evaluate BODY as a pure Calc computation with pinned ambient state.
Calc reads session variables while computing; binding them all here in
one place is what lets this module promise that a Calc-backed operation
is a function of its arguments alone: no `Working...' chatter, radians,
exact results preferred, no symbolic mode, and the working precision
bound to PREC when PREC is non-nil (nil keeps Calc's default, 12
significant digits)."
  (declare (indent 1) (debug t))
  ;; The precision override lives in `calc-internal-prec''s own init:
  ;; a `let' binds in parallel, so init forms see only the enclosing
  ;; environment -- a sibling binding would still be void there.
  `(progn
     (tl-calc-ensure)
     (let ((calc-display-working-message nil)
           (calc-angle-mode 'rad)
           (calc-prefer-frac t)
           (calc-symbolic-mode nil)
           (calc-internal-prec (or ,prec calc-internal-prec)))
       ,@body)))

(defun tl-exact-number-p (x)
  "Return non-nil when X is a value of the Calc-backed tower.
A fraction (a `frac' cons), a complex (a `cplx' cons) or a bigfloat (a
`float' cons).  Native Elisp numbers stay on the fast path: Elisp
bignums are exact integers and Doubles are the `DoubleFloat' model."
  (and (consp x) (memq (car x) '(frac cplx float))))

(defun tl-number-literal-p (x)
  "Return non-nil when X is a tower number written by the reader.
The reader spells `1/2' as a `frac' cons and `1+2i' as a `cplx' cons.
Those conses are self-evaluating, so the evaluator and the type checker
both need to recognise them before they take the cons for an
application.  A bigfloat cons is not a literal: the reader has no
syntax for one, so `(float M E)' may remain an ordinary call."
  (and (consp x) (memq (car x) '(frac cplx))))

(defun tl--nan-p (x)
  "Return non-nil when X is a NaN."
  (and (floatp x) (isnan x)))

(defun tl--infinite-p (x)
  "Return non-nil when X is positive or negative infinity."
  (and (floatp x) (= (abs x) 1.0e+INF)))

(defun tl--special-float-p (x)
  "Return non-nil when X is an infinity or a NaN."
  (or (tl--nan-p x) (tl--infinite-p x)))

(defun tl--exact-zero-p (x)
  "Return non-nil when X is exactly zero.
Fractions are normalised, so a `frac' is zero exactly when its
numerator is.  A complex is exactly zero when both parts are; a native
double, however, is inexact even when its value is 0.0."
  (cond ((integerp x) (zerop x))
        ((tl-fraction-p x) (zerop (nth 1 x)))
        ((tl-complex-p x) (and (tl--exact-zero-p (nth 1 x))
                               (tl--exact-zero-p (nth 2 x))))
        (t nil)))

(defun tl--inexact-zero-p (x)
  "Return non-nil when X is an inexact zero, 0.0 or -0.0 included."
  (cond ((floatp x) (and (zerop x) (not (tl--special-float-p x))))
        ((tl-bigfloat-p x) (zerop (nth 1 x)))
        ((tl-complex-p x) (and (tl--inexact-zero-p (nth 1 x))
                               (tl--inexact-zero-p (nth 2 x))))
        (t nil)))

(defun tl--complex-parts (x)
  "Return X as a `(REAL . IMAGINARY)' pair, treating a real as `(x . 0)'."
  (if (tl-complex-p x)
      (cons (nth 1 x) (nth 2 x))
    (cons x 0)))

;;;; Fractions

(defun tl-fraction (n d)
  "Return the exact fraction N/D, normalised.
N and D are integers (a `Fraction' is over `Integer'); a non-integer
operand or a zero D signals `termlisp-eval-error'."
  (unless (and (integerp n) (integerp d))
    (signal 'termlisp-eval-error '("Fraction operands must be integers")))
  (when (zerop d)
    (signal 'termlisp-eval-error '("Division by zero constructing a Fraction")))
  (tl-calc-pure nil (math-normalize (list 'frac n d))))

(defun tl-fraction-p (x)
  "Return non-nil when X is an exact fraction."
  (and (consp x) (eq (car x) 'frac)))

(defun tl-fraction-numerator (x)
  "Return the numerator of the fraction X."
  (nth 1 x))

(defun tl-fraction-denominator (x)
  "Return the denominator of the fraction X."
  (nth 2 x))

;;;; Complex numbers

(defun tl-complex (re im)
  "Return the complex number with real part RE and imaginary part IM.
An exact-zero imaginary part collapses to the real number RE, as R6RS
requires.  If either part is inexact, both are made inexact, which is
how the tower keeps a complex number's components at one exactness."
  (cond
   ((tl--exact-zero-p im) re)
   ((or (tl-num-inexact-p re) (tl-num-inexact-p im))
    (list 'cplx (tl-num-inexact re) (tl-num-inexact im)))
   (t (list 'cplx re im))))

(defun tl-complex-p (x)
  "Return non-nil when X is a complex number."
  (and (consp x) (eq (car x) 'cplx)))

(defun tl-complex-real (x)
  "Return the real part of the complex number X."
  (nth 1 x))

(defun tl-complex-imag (x)
  "Return the imaginary part of the complex number X."
  (nth 2 x))

;;;; Bigfloats

(defun tl-bigfloat-p (x)
  "Return non-nil when X is a Calc bigfloat."
  (and (consp x) (eq (car x) 'float)))

(defun tl--bigfloat-positional (m e)
  "Render the decimal M times ten to the E positionally.
M is an integer; the caller supplies the sign in M itself."
  (let* ((neg (< m 0))
         (digits (number-to-string (abs m)))
         (n (length digits)))
    (concat (if neg "-" "")
            (cond ((>= e 0)
                   (concat digits (make-string e ?0)))
                  ((<= (- e) n)
                   (let ((head (substring digits 0 (+ n e))))
                     (concat (if (zerop (length head)) "0" head) "."
                             (substring digits (+ n e)))))
                  (t
                   (concat "0." (make-string (- (- e) n) ?0) digits))))))

(defun tl-bigfloat->string (x)
  "Render the bigfloat X as a decimal string.
A bigfloat is the finite decimal MANT times ten to the EXPT, so the
rendering is exact.  As with a double, a leading digit at the tenth
power of ten or beyond, or below the minus third, switches to
exponential notation; a bigfloat can carry an exponent far outside the
double range, and its exact expansion there would run to hundreds of
digits.  The exponent is decimal, with no plus sign and no leading
zeroes, so 413 times ten to the 1453 is `4.13e1455'."
  (let ((m (nth 1 x)) (e (nth 2 x)))
    (if (zerop m)
        "0"
      (let* ((raw (number-to-string (abs m)))
             (digits (replace-regexp-in-string "0+\\'" "" raw))
             (lead (+ e (length raw) -1)))
        (if (or (<= lead -4) (>= lead 10))
            (concat (if (< m 0) "-" "")
                    (substring digits 0 1)
                    (if (> (length digits) 1)
                        (concat "." (substring digits 1))
                      "")
                    "e" (number-to-string lead))
          (tl--bigfloat-positional m e))))))

(defconst tl--smallest-normal-double 2.2250738585072014e-308
  "The smallest positive normal IEEE double.")

(defun tl--double-significand-width (x)
  "Return the number of significant bits in the finite double X.
A normal value carries a full 53-bit significand, a subnormal one only
the bits its fraction actually uses, and zero none.  Scaling a
subnormal by two powers of 2^537 is exact and brings its fraction into
a range Elisp can truncate."
  (cond
   ((zerop x) 0)
   ((>= (abs x) tl--smallest-normal-double) 53)
   (t
    (tl--bit-length
     (truncate (* (abs x) (expt 2.0 537) (expt 2.0 537)))))))

(defun tl--strip-leading-zeroes (s)
  "Return S without its leading zeroes."
  (replace-regexp-in-string "\\`0+" "" s))

(defun tl--float-parts-from-string (s &optional exponentp)
  "Return the significant digits and leading exponent of S.
S is unsigned and positional; with EXPONENTP a decimal exponent follows
an `e'.  The result is `(DIGITS . E)', where DIGITS keeps no leading or
trailing zeroes and the value is the first digit, a radix point, the
rest, times the radix to the E.  E is the exponent of the first digit,
so 0.0012 gives DIGITS `12' and E -3."
  (let* ((epos (and exponentp (string-match "[eE]" s)))
         (exp (if epos (string-to-number (substring s (1+ epos))) 0))
         (mant (if epos (substring s 0 epos) s))
         (dot (string-match "\\." mant))
         (before (if dot dot (length mant)))
         (raw (if dot
                  (concat (substring mant 0 dot) (substring mant (1+ dot)))
                mant))
         (digits (tl--strip-leading-zeroes raw)))
    (if (string= digits "")
        (cons "0" 0)
      (let ((lead (- (length raw) (length digits))))
        (cons (replace-regexp-in-string "0+\\'" "" digits)
              (+ (- before 1 lead) exp))))))

(defun tl--format-real-digits (neg digits e radix)
  "Render NEG, DIGITS and E as a float in RADIX.
E is the exponent of the leading digit.  Chez switches to exponential
notation when that exponent is at most -4 or at least 10 (for radix ten
and below), and always prints a radix above ten positionally; its
exponent carries no plus sign and is itself spelled in RADIX."
  (let ((sign (if neg "-" "")))
    (if (and (<= radix 10) (or (<= e -4) (>= e 10)))
        (concat sign
                (substring digits 0 1)
                (if (> (length digits) 1)
                    (concat "." (substring digits 1))
                  "")
                "e" (tl--int->radix e radix))
      (concat sign
              (if (>= e 0)
                  (let ((int-len (1+ e))
                        (len (length digits)))
                    (cond ((> len int-len)
                           (concat (substring digits 0 int-len)
                                   "." (substring digits int-len)))
                          ((= len int-len)
                           (concat digits ".0"))
                          (t
                           (concat digits
                                   (make-string (- int-len len) ?0)
                                   ".0"))))
                (concat "0." (make-string (- -1 e) ?0) digits))))))

(defun tl--double->string-bare (x)
  "Render the Elisp float X in R6RS notation, without a width suffix.
The special values get the spellings the standard reserves for them
(`+inf.0', `-inf.0', `+nan.0').  A finite value keeps Elisp's shortest
round-tripping digits but takes Chez's spelling: positional between
1e-3 and 1e9, exponential outside that range, with no plus sign and no
leading zeroes in the exponent."
  (cond
   ((isnan x) "+nan.0")
   ((= x 1.0e+INF) "+inf.0")
   ((= x -1.0e+INF) "-inf.0")
   ((zerop x) (if (tl--negative-zero-p x) "-0.0" "0.0"))
   (t
    (let* ((s (format "%s" x))
           (neg (string-prefix-p "-" s))
           (parts (tl--float-parts-from-string
                   (if neg (substring s 1) s) t)))
      (tl--format-real-digits neg (car parts) (cdr parts) 10)))))

(defun tl--double->string (x)
  "Render the Elisp float X in R6RS external notation.
A subnormal double spells its actual mantissa width as `|P', as R6RS
recommends and Chez does, so the printed form reads back unchanged."
  (let ((s (tl--double->string-bare x)))
    (if (or (isnan x) (= (abs x) 1.0e+INF))
        s
      (let ((m (tl--double-significand-width x)))
        (if (and (> m 0) (< m 53))
            (concat s "|" (number-to-string m))
          s)))))

(defun tl--double-actual-significand-width (x)
  "Return the number of significand bits the finite double X really uses.
Unlike `tl--double-significand-width', which follows Chez in giving a
normal value the full 53 bits, this counts only the bits up to the last
one set: a dyadic such as 0.5 needs one bit, not 53.  R6RS calls for
this smaller number when it asks for the least mantissa width that
still reads back as X.  Scaling by powers of two is exact, so the
significand recovered here is exact even for a subnormal."
  (if (zerop x)
      0
    (let ((v (abs x)))
      (while (>= v 2.0) (setq v (/ v 2.0)))
      (while (< v 1.0) (setq v (* v 2.0)))
      (let ((sig (truncate (* v (expt 2.0 52)))))
        (while (zerop (logand sig 1))
          (setq sig (ash sig -1)))
        (tl--bit-length sig)))))

(defun tl--decimal-significant-digits (s)
  "Return the number of significant digits in the decimal string S.
Leading and trailing zeroes do not count, and neither does an exponent,
which is R6RS's count for the minimum-digit rule."
  (let* ((body (if (string-match "[eE]" s)
                   (substring s 0 (string-match "[eE]" s))
                 s))
         (ds (replace-regexp-in-string "[^0-9]" "" body)))
    (setq ds (replace-regexp-in-string "\\`0+" "" ds))
    (setq ds (replace-regexp-in-string "0+\\'" "" ds))
    (length ds)))

(defun tl--decimal-candidate (m q exponentp)
  "Render M times ten to the Q in external notation.
EXPONENTP selects scientific notation, matching the spelling of the
value's ordinary shortest representation; otherwise the rendering is
positional and keeps a decimal point, as R6RS asks of an inexact
decimal result."
  (if exponentp
      (let* ((s (number-to-string m))
             (n (length s))
             (e (+ q n -1)))
        (concat (substring s 0 1)
                (when (> n 1) (concat "." (substring s 1)))
                "e" (number-to-string e)))
    (let ((s (tl--bigfloat-positional m q)))
      (if (string-match-p "\\." s) s (concat s ".0")))))

(defun tl--strip-decimal-zeroes (m q)
  "Strip trailing decimal zeroes from M, folding them into Q.
Return the pair `(M . Q)'."
  (while (zerop (mod m 10))
    (setq m (/ m 10) q (1+ q)))
  (cons m q))

(defun tl--shortest-decimal-with-precision (x p)
  "Return the shortest decimal string which, read with `|P', is X.
X is a finite non-zero double and P is at least its actual significand
width.  R6RS requires the fewest significant decimal digits that make
the round trip work, so this searches the bracketing P-digit decimals
from one digit upwards, verifying each with the reader itself."
  (let* ((neg (< x 0))
         (bare (tl--double->string-bare x))
         (exponentp (and (string-match-p "[eE]" bare) t))
         (kmax (tl--decimal-significant-digits bare))
         (bf (tl--double->bigfloat (abs x)))
         (m (nth 1 bf))
         (e (nth 2 bf))
         (digits (number-to-string m))
         (len (length digits))
         (found nil)
         (k 1))
    (while (and (not found) (<= k kmax) (<= k len))
      (let* ((q (+ e (- len k)))
             (prefix (string-to-number (substring digits 0 k)))
             ;; The two k-digit decimals that bracket X.  A rounding
             ;; cell can be asymmetric at a binade boundary, so both
             ;; sides are worth checking.
             (hi (tl--strip-decimal-zeroes (1+ prefix) q))
             (lo (tl--strip-decimal-zeroes prefix q)))
        (dolist (cand (list hi lo))
          (unless found
            (let* ((body (tl--decimal-candidate (car cand) (cdr cand)
                                                exponentp))
                   (s (concat (if neg "-" "") body
                              "|" (number-to-string p))))
              (when (eql (termlisp--string->number s 10) x)
                (setq found s))))))
      (setq k (1+ k)))
    (or found
        ;; The ordinary shortest spelling always reads back, because P
        ;; is at least X's actual significand width.
        (concat bare "|" (number-to-string p)))))

(defun tl--double->string-with-precision (x precision)
  "Render the finite double X in base ten with an explicit width.
The width is the least p at least PRECISION for which the printed
string reads back as X, as R6RS specifies; a normal double may need
fewer than 53 bits (0.5 needs one), and zero needs none.  When the
width is below double precision the decimal digits are shortened to
the fewest that still round-trip."
  (if (or (isnan x) (= (abs x) 1.0e+INF))
      (tl--double->string-bare x)
    (let ((p (max precision (tl--double-actual-significand-width x))))
      (if (or (zerop x) (>= p 53))
          (concat (tl--double->string-bare x)
                  "|" (number-to-string p))
        (tl--shortest-decimal-with-precision x p)))))

(defun tl-bigfloat (x prec)
  "Return X as a Calc bigfloat rounded to PREC significant digits.
X may be an integer, an Elisp float, a fraction or a bigfloat.  The
value is converted exactly where it is finite (an integer is whole, a
double's decimal expansion is finite, a bigfloat already carries its
digits) and PREC then rounds it: 12345 at PREC 2 is 1.2e4, and a
fraction divides at PREC, so an inexact quotient is carried to PREC
significant digits.  Normalisation strips trailing zeros, so a value
representable in fewer digits keeps the short form.  A complex X, a
non-finite float or a PREC below one signals `termlisp-eval-error'."
  (tl-calc-ensure)
  (unless (and (integerp prec) (> prec 0))
    (signal 'termlisp-eval-error
            '("bigfloat precision must be a positive integer")))
  (when (tl-complex-p x)
    (signal 'termlisp-eval-error
            '("cannot convert a complex number to a bigfloat")))
  (tl-calc-pure prec
    (cond ((integerp x) (math-normalize (math-make-float x 0)))
          ((floatp x) (math-normalize (tl--double->bigfloat x)))
          ((tl-fraction-p x)
           (math-div (math-make-float (nth 1 x) 0) (nth 2 x)))
          ((tl-bigfloat-p x) (math-normalize x))
          (t (signal 'termlisp-eval-error
                     (list (format "bigfloat expects a number, got %s" (tl-value->message x))))))))

;; The bigfloat owns its printed form (see `tl-value-printers'); the
;; renderers in `termlisp-builtins' and `termlisp-eval' consult it.
(add-to-list 'tl-value-printers (cons #'tl-bigfloat-p #'tl-bigfloat->string))

;;;; The Elisp-double bridge
;;
;; Calc's inexact type is the bigfloat; an Elisp float is not a Calc
;; number, and a Calc function that meets one dies of
;; `wrong-type-argument' (on Emacs 32, `(math-float 0.5)' is
;; `(car 0.5)').  A double is a finite decimal, so `format' prints its
;; exact expansion and parsing that expansion loses nothing.

(defun tl--double->bigfloat (x)
  "Return the exact value of the Elisp float X as a normalised bigfloat.
Signal `termlisp-eval-error' when X is not finite.  Normalisation runs
at a precision above any expansion, so it only strips trailing zeros."
  (tl-calc-ensure)
  (cond ((= x 0.0) '(float 0 0))
        ((or (isnan x) (= (abs x) 1.0e+INF))
         (signal 'termlisp-eval-error
                 '("cannot build a bigfloat from a non-finite number")))
        (t
         (let* ((spec (format "%.1769e" x))
                (split (string-match "e" spec))
                (mant (substring spec 0 split))
                (exp10 (string-to-number (substring spec (1+ split))))
                (neg (string-prefix-p "-" mant))
                (digits (replace-regexp-in-string "[-.]" "" mant))
                (m (string-to-number digits)))
           (let ((calc-internal-prec (1+ (length digits))))
             (math-normalize
              (math-make-float (if neg (- m) m)
                               (- exp10 (1- (length digits))))))))))

(defun tl--to-calc (x)
  "Return X in a representation Calc's arithmetic accepts.
An Elisp float becomes the bigfloat of its exact value; a complex
number has both parts converted; integers, fractions and bigfloats
pass through unchanged."
  (cond ((floatp x) (tl--double->bigfloat x))
        ((tl-complex-p x)
         (list 'cplx (tl--to-calc (nth 1 x)) (tl--to-calc (nth 2 x))))
        (t x)))

(defun tl--bigfloat->exact (x)
  "Return the exact fraction equal to the bigfloat X.
A bigfloat is a finite decimal, so M times ten to the EXPT is exactly
M divided by ten to the -EXPT while EXPT is negative."
  (let ((m (nth 1 x)) (e (nth 2 x)))
    (tl-calc-ensure)
    (math-normalize
     (if (>= e 0)
         (list 'frac (* m (expt 10 e)) 1)
       (list 'frac m (expt 10 (- e)))))))

(defun tl--to-exact (x)
  "Return X as an exact Calc number: an integer or a fraction.
Doubles and bigfloats are finite decimals, so the conversion loses
nothing; integers and fractions are unchanged.  Comparisons run on
this form because Calc's own mixed bigfloat/fraction comparison
rounds instead of comparing exactly (on Emacs 32, `math-equal' of
0.1 and 1/10 is nil)."
  (cond ((floatp x) (tl--bigfloat->exact (tl--double->bigfloat x)))
        ((tl-bigfloat-p x) (tl--bigfloat->exact x))
        (t x)))

;;;; Arithmetic: dispatch to Calc when a tower operand is involved
;;
;; A native double is not a Calc number, and the special IEEE values
;; (`+inf.0', `-inf.0', `+nan.0') have no exact decimal expansion at
;; all, so an operation that meets one takes the native path.  That is
;; also the path that gives the R6RS answers `(+ 1/2 +inf.0)' and
;; `(* 0.0 +nan.0)' want.  Exact operands keep the exact path; a
;; complex number is folded over its real and imaginary parts instead
;; of being handed to Calc as a whole.

(defun tl--exact-op (calc-op native-op a b)
  "Apply CALC-OP to A and B when either is on the tower, else NATIVE-OP.
An Elisp double operand is converted first, because Calc's inexact
type is the bigfloat; both operators are binary and no complex/real
ordering is implied."
  (if (or (tl-exact-number-p a) (tl-exact-number-p b))
      (tl-calc-pure nil (funcall calc-op (tl--to-calc a) (tl--to-calc b)))
    (funcall native-op a b)))

(defun tl--parts (x)
  "Return X as a `(REAL . IMAGINARY)' pair, treating a real as `(x . 0)'."
  (if (tl-complex-p x)
      (cons (nth 1 x) (nth 2 x))
    (cons x 0)))

(defun tl--scalar-add (a b)
  "Add the real numbers A and B.
A special float takes the native IEEE path; exact and tower operands
keep their representation."
  (if (or (tl--special-float-p a) (tl--special-float-p b)
          (floatp a) (floatp b))
      (+ (tl--num->double a) (tl--num->double b))
    (tl--exact-op #'math-add #'+ a b)))

(defun tl--scalar-sub (a b)
  "Subtract the real number B from the real number A."
  (if (or (tl--special-float-p a) (tl--special-float-p b)
          (floatp a) (floatp b))
      (- (tl--num->double a) (tl--num->double b))
    (tl--exact-op #'math-sub #'- a b)))

(defun tl--scalar-mul (a b)
  "Multiply the real numbers A and B.
An exact zero wins over every value, NaN and infinity included, which
is the R6RS rule for multiplication; an inexact zero does not."
  (cond
   ((or (tl--exact-zero-p a) (tl--exact-zero-p b)) 0)
   ((or (tl--special-float-p a) (tl--special-float-p b)
        (floatp a) (floatp b))
    (* (tl--num->double a) (tl--num->double b)))
   (t (tl--exact-op #'math-mul #'* a b))))

(defun tl--scalar-div (a b)
  "Divide the real number A by the real number B.
An exact zero divisor is an error.  An exact zero numerator divided by
a non-zero inexact value stays exact, as R6RS says.  A non-zero value
divided by an inexact zero follows IEEE and answers an infinity, and
0.0 divided by 0.0 answers a NaN."
  (cond
   ((tl--exact-zero-p b)
    (signal 'termlisp-eval-error '("Division by zero")))
   ((tl--exact-zero-p a) 0)
   ((or (tl--special-float-p a) (tl--special-float-p b))
    (/ (tl--num->double a) (tl--num->double b)))
   ((and (floatp b) (zerop b))
    (/ (tl--num->double a) b))
   ((or (tl-bigfloat-p a) (tl-bigfloat-p b))
    (tl-calc-pure nil (math-div (tl--to-calc a) (tl--to-calc b))))
   ((or (floatp a) (floatp b))
    (/ (tl--num->double a) (tl--num->double b)))
   (t (tl-calc-pure nil (math-div (tl--to-calc a) (tl--to-calc b))))))

(defun tl-num-add (a b)
  "Add A and B, exactly when either is exact, natively otherwise."
  (if (or (tl-complex-p a) (tl-complex-p b))
      (let ((ap (tl--parts a)) (bp (tl--parts b)))
        (tl-complex (tl--scalar-add (car ap) (car bp))
                    (tl--scalar-add (cdr ap) (cdr bp))))
    (tl--scalar-add a b)))

(defun tl-num-sub (a b)
  "Subtract B from A, exactly when either is exact, natively otherwise."
  (if (or (tl-complex-p a) (tl-complex-p b))
      (let ((ap (tl--parts a)) (bp (tl--parts b)))
        (tl-complex (tl--scalar-sub (car ap) (car bp))
                    (tl--scalar-sub (cdr ap) (cdr bp))))
    (tl--scalar-sub a b)))

(defun tl-num-mul (a b)
  "Multiply A and B, exactly when either is exact, natively otherwise."
  (if (or (tl-complex-p a) (tl-complex-p b))
      (if (or (tl--exact-zero-p a) (tl--exact-zero-p b))
          0
        (let* ((ap (tl--parts a)) (bp (tl--parts b))
               (ar (car ap)) (ai (cdr ap))
               (br (car bp)) (bi (cdr bp)))
          (tl-complex
           (tl--scalar-sub (tl--scalar-mul ar br) (tl--scalar-mul ai bi))
           (tl--scalar-add (tl--scalar-mul ar bi) (tl--scalar-mul ai br)))))
    (tl--scalar-mul a b)))

(defun tl-num-div (a b)
  "Divide A by B exactly, as a fraction.
Used for the `Fraction'/`Complex' domains, where `/` is exact division.
An inexact operand (bigfloat or double) carries the quotient at Calc's
working precision (12 significant digits); a non-finite operand uses
IEEE."
  (if (or (tl-complex-p a) (tl-complex-p b))
      (let* ((ap (tl--parts a)) (bp (tl--parts b))
             (ar (car ap)) (ai (cdr ap))
             (br (car bp)) (bi (cdr bp))
             (den (tl--scalar-add (tl--scalar-mul br br)
                                  (tl--scalar-mul bi bi))))
        (when (tl--exact-zero-p den)
          (signal 'termlisp-eval-error '("Division by zero")))
        (tl-complex
         (tl--scalar-div (tl--scalar-add (tl--scalar-mul ar br)
                                         (tl--scalar-mul ai bi))
                         den)
         (tl--scalar-div (tl--scalar-sub (tl--scalar-mul ai br)
                                         (tl--scalar-mul ar bi))
                         den)))
    (tl--scalar-div a b)))

(defun tl-num-quo (a b)
  "Truncating integer quotient of A and B (Aldor `quo')."
  (when (tl--exact-zero-p b)
    (signal 'termlisp-eval-error '("Division by zero")))
  (cond
   ((or (tl--special-float-p a) (tl--special-float-p b))
    (cond ((or (tl--nan-p a) (tl--nan-p b)) (* a b))
          ((tl--infinite-p b) (* (if (< (tl--num->double a) 0) -1.0 1.0)
                                 (* 0.0 (tl--num->double b))))
          (t (truncate (tl--num->double a) (tl--num->double b)))))
   ((or (tl-exact-number-p a) (tl-exact-number-p b))
    (tl-calc-pure nil (math-trunc (math-div (tl--to-calc a) (tl--to-calc b)))))
   (t (truncate a b))))

(defun tl--inexact-contagion (value a b)
  "Return VALUE as inexact when either A or B is inexact."
  (if (or (tl-num-inexact-p a) (tl-num-inexact-p b))
      (tl-num-inexact value)
    value))

(defun tl--floor-div (a b)
  "Return R6RS `div' of A and B: the quotient whose remainder is >= 0."
  (when (tl--exact-zero-p b)
    (signal 'termlisp-eval-error '("Division by zero")))
  (cond
   ((or (tl--nan-p a) (tl--nan-p b)) 0.0e+NaN)
   ((tl--infinite-p b)
    (/ (tl--num->double a) (tl--num->double b)))
   ((tl--infinite-p a) a)
   ((and (floatp b) (zerop b))
    (/ (tl--num->double a) b))
   (t
    (let* ((q (tl-num-div a b))
           (r (if (tl-num-less-p b 0) (tl-num-ceiling q) (tl-num-floor q))))
      (tl--inexact-contagion r a b)))))

(defun tl--floor-mod (a b)
  "Return R6RS `mod' of A and B: the remainder in [0, |B|)."
  (when (tl--exact-zero-p b)
    (signal 'termlisp-eval-error '("Division by zero")))
  (cond
   ((or (tl--nan-p a) (tl--nan-p b) (tl--infinite-p a) (tl--infinite-p b))
    0.0e+NaN)
   ((and (floatp b) (zerop b)) 0.0e+NaN)
   (t (tl-num-sub a (tl-num-mul b (tl--floor-div a b))))))

(defun tl--div0 (a b)
  "Return R6RS `div0' of A and B: the quotient nearest A/B."
  (when (tl--exact-zero-p b)
    (signal 'termlisp-eval-error '("Division by zero")))
  (cond
   ((or (tl--nan-p a) (tl--nan-p b)) 0.0e+NaN)
   ((tl--infinite-p b)
    (if (tl-num-less-p b 0) -1.0 1.0))
   ((tl--infinite-p a) a)
   ((and (floatp b) (zerop b))
    (/ (tl--num->double a) b))
   (t
    (let* ((q (tl--inexact-contagion (tl-num-round (tl-num-div a b)) a b))
           (r (tl-num-sub a (tl-num-mul b q)))
           (half (tl-num-div (tl-num-magnitude b) 2))
           (step (if (tl-num-less-p b 0) -1 1)))
      (cond ((not (tl-num-less-p r half)) (tl-num-add q step))
            ((tl-num-less-p r (tl-num-neg half)) (tl-num-sub q step))
            (t q))))))

(defun tl--mod0 (a b)
  "Return R6RS `mod0' of A and B: the remainder nearest zero."
  (when (tl--exact-zero-p b)
    (signal 'termlisp-eval-error '("Division by zero")))
  (cond
   ((or (tl--nan-p a) (tl--nan-p b) (tl--infinite-p a) (tl--infinite-p b))
    0.0e+NaN)
   ((and (floatp b) (zerop b)) 0.0e+NaN)
   (t (tl-num-sub a (tl-num-mul b (tl--div0 a b))))))

(defun tl--integral-value (x name)
  "Return X as an exact Elisp integer, or signal naming NAME.
An inexact integer such as 5.0 is accepted, as R6RS's `gcd' and `lcm'
require; a non-integral value is not."
  (unless (tl-num-integer-p x)
    (signal 'termlisp-type-error
            (list (format "%s expects an integer, got %s" name (tl-value->message x)))))
  (let ((e (tl-num-exact x)))
    (cond ((integerp e) e)
          ((and (tl-fraction-p e) (= (nth 2 e) 1)) (nth 1 e))
          (t (signal 'termlisp-type-error
                     (list (format "%s expects an integer, got %s" name (tl-value->message x))))))))

(defun tl-num-gcd2 (a b)
  "Return the greatest common divisor of the integers A and B.
The answer is inexact when either argument is, as R6RS specifies."
  (let ((ia (tl--integral-value a 'gcd))
        (ib (tl--integral-value b 'gcd)))
    (let ((g (cl-gcd ia ib)))
      (if (or (tl-num-inexact-p a) (tl-num-inexact-p b))
          (float g)
        g))))

(defun tl-num-lcm2 (a b)
  "Return the least common multiple of the integers A and B.
Zero is absorbing, and the answer is inexact when either argument is."
  (let ((ia (tl--integral-value a 'lcm))
        (ib (tl--integral-value b 'lcm)))
    (let ((r (if (or (zerop ia) (zerop ib))
                 0
               (abs (/ (* ia ib) (cl-gcd ia ib))))))
      (if (or (tl-num-inexact-p a) (tl-num-inexact-p b))
          (float r)
        r))))

(defun tl-num-zero-p (x)
  "Return non-nil when X is numerically zero."
  (cond ((tl-fraction-p x) (zerop (tl-fraction-numerator x)))
        ((tl-complex-p x) (and (tl-num-zero-p (tl-complex-real x))
                               (tl-num-zero-p (tl-complex-imag x))))
        ((tl-bigfloat-p x) (zerop (nth 1 x)))
        (t (and (numberp x) (zerop x)))))

(defun tl-num-less-p (a b)
  "Return non-nil when A is numerically less than B.
The order covers the whole tower across representations -- fractions,
bigfloats, doubles and integers compare by exact value -- because a
tower operand sends both sides to Calc as exact fractions.  A complex
operand has no order and signals `termlisp-eval-error'."
  (when (or (tl-complex-p a) (tl-complex-p b))
    (signal 'termlisp-eval-error '("Complex numbers have no order")))
  (cond
   ((or (tl--nan-p a) (tl--nan-p b)) nil)
   ((or (tl--special-float-p a) (tl--special-float-p b))
    (< (tl--num->double a) (tl--num->double b)))
   ((and (numberp a) (numberp b)) (< a b))
   (t (tl-calc-pure nil (math-lessp (tl--to-exact a) (tl--to-exact b))))))

(defun tl-num-less-equal-p (a b)
  "Return non-nil when A is numerically less than or equal to B.
A NaN operand makes every ordering comparison false, as IEEE and R6RS
require."
  (cond ((or (tl--nan-p a) (tl--nan-p b)) nil)
        (t (or (tl-num-less-p a b) (tl-num-equal-p a b)))))

(defun tl-num-greater-p (a b)
  "Return non-nil when A is numerically greater than B."
  (tl-num-less-p b a))

(defun tl-num-greater-equal-p (a b)
  "Return non-nil when A is numerically greater than or equal to B."
  (tl-num-less-equal-p b a))

;;;; R6RS-style predicates

(defun tl-num-number-p (x)
  "Return non-nil when X is a number in the R6RS tower.
An Elisp number is an exact integer or an inexact double; a `frac',
`cplx' or `float' cons is the Calc-backed exact fraction, complex
number or bigfloat."
  (or (numberp x) (tl-exact-number-p x)))

(defun tl-num-complex-p (x)
  "Return non-nil when X is a complex number.
Every number is complex in the R6RS tower, reals included."
  (tl-num-number-p x))

(defun tl-num-real-p (x)
  "Return non-nil when X is a real number.
A complex value is real exactly when its imaginary part is an exact
zero, so `1+0i' is real but `1+0.0i' is not, as R6RS specifies."
  (cond ((numberp x) t)
        ((tl-fraction-p x) t)
        ((tl-bigfloat-p x) t)
        ((tl-complex-p x) (tl--exact-zero-p (nth 2 x)))
        (t nil)))

(defun tl--finite-double-p (x)
  "Return non-nil when X is a finite Elisp float."
  (and (floatp x)
       (not (or (isnan x) (= (abs x) 1.0e+INF)))))

(defun tl--bigfloat-integer-p (x)
  "Return non-nil when bigfloat X has no fractional part."
  (let ((m (nth 1 x))
        (e (nth 2 x)))
    (or (zerop m)
        (>= e 0)
        (zerop (mod m (expt 10 (- e)))))))

(defun tl-num-rational-p (x)
  "Return non-nil when X is a rational number.
Exact integers and fractions qualify, and so does a finite inexact
real: its decimal expansion is a rational value.  An infinity or NaN
is real but not rational."
  (cond ((integerp x) t)
        ((tl-fraction-p x) t)
        ((tl-bigfloat-p x) t)
        ((floatp x) (tl--finite-double-p x))
        ((tl-complex-p x)
         (and (tl--exact-zero-p (nth 2 x))
              (tl-num-rational-p (nth 1 x))))
        (t nil)))

(defun tl-num-integer-p (x)
  "Return non-nil when X is an integer.
An inexact real whose value is whole is an integer, as R6RS says."
  (cond ((integerp x) t)
        ((tl-fraction-p x) (= 1 (nth 2 x)))
        ((tl-bigfloat-p x) (tl--bigfloat-integer-p x))
        ((floatp x) (and (tl--finite-double-p x) (= x (truncate x))))
        ((tl-complex-p x)
         (and (tl--exact-zero-p (nth 2 x))
              (tl-num-integer-p (nth 1 x))))
        (t nil)))

(defun tl-num-exact-p (x)
  "Return non-nil when X is exact.
Exact values are integers, fractions, and complex numbers whose two
parts are both exact."
  (cond ((integerp x) t)
        ((tl-fraction-p x) t)
        ((tl-complex-p x)
         (and (tl-num-exact-p (nth 1 x))
              (tl-num-exact-p (nth 2 x))))
        (t nil)))

(defun tl-num-inexact-p (x)
  "Return non-nil when X is an inexact number."
  (and (tl-num-number-p x) (not (tl-num-exact-p x))))

(defun tl-num-real-valued-p (x)
  "Return non-nil when X has a real value.
Unlike `real?', this accepts a complex whose imaginary part is an
inexact zero, which is what R6RS's `real-valued?' asks."
  (cond ((not (tl-num-number-p x)) nil)
        ((tl-complex-p x) (tl-num-zero-p (nth 2 x)))
        (t t)))

(defun tl-num-rational-valued-p (x)
  "Return non-nil when X has a rational value."
  (cond ((not (tl-num-number-p x)) nil)
        ((tl-complex-p x)
         (and (tl-num-zero-p (nth 2 x))
              (tl-num-rational-p (nth 1 x))))
        (t (tl-num-rational-p x))))

(defun tl-num-integer-valued-p (x)
  "Return non-nil when X has an integer value."
  (cond ((not (tl-num-number-p x)) nil)
        ((tl-complex-p x)
         (and (tl-num-zero-p (nth 2 x))
              (tl-num-integer-p (nth 1 x))))
        (t (tl-num-integer-p x))))

;;;; R6RS-style accessors and conversions

(defun tl--num->exact (x)
  "Return the real number X as a Calc exact value (integer or fraction)."
  (cond ((integerp x) x)
        ((tl-fraction-p x) x)
        ((floatp x) (tl--bigfloat->exact (tl--double->bigfloat x)))
        ((tl-bigfloat-p x) (tl--bigfloat->exact x))
        (t (signal 'termlisp-type-error
                   (list (format "Expected a real number, got %s" (tl-value->message x)))))))

(defun tl--num->double (x)
  "Return the real number X as an Elisp double."
  (cond ((floatp x) x)
        ((integerp x) (float x))
        ((tl-fraction-p x) (/ (float (nth 1 x)) (float (nth 2 x))))
        ((tl-bigfloat-p x) (string-to-number (tl-bigfloat->string x)))
        (t (signal 'termlisp-type-error
                   (list (format "Expected a real number, got %s" (tl-value->message x)))))))

(defun tl-num-real-part (x)
  "Return the real part of the number X."
  (cond ((tl-complex-p x) (nth 1 x))
        ((tl-num-number-p x) x)
        (t (signal 'termlisp-type-error
                   (list (format "real-part expects a number, got %s" (tl-value->message x)))))))

(defun tl-num-imag-part (x)
  "Return the imaginary part of the number X."
  (cond ((tl-complex-p x) (nth 2 x))
        ((tl-num-real-p x) 0)
        (t (signal 'termlisp-type-error
                   (list (format "imag-part expects a number, got %s" (tl-value->message x)))))))

(defun tl--power-of-two-radix-p (radix)
  "Return non-nil when RADIX is a power of two."
  (let ((r radix))
    (while (and (> r 1) (zerop (mod r 2)))
      (setq r (/ r 2)))
    (= r 1)))

(defun tl--fraction->positional (n d radix)
  "Render the non-negative fraction N/D positionally in RADIX.
The expansion must terminate, which holds for the dyadic values of
every IEEE double in a power-of-two radix."
  (unless (and (integerp radix) (>= radix 2) (<= radix 36))
    (signal 'termlisp-eval-error
            (list (format "Radix must be an integer from 2 to 36, got %s"
                          (tl-value->message radix)))))
  (let ((int (/ n d))
        (rem (mod n d))
        (digits nil))
    (while (> rem 0)
      (setq rem (* rem radix))
      (push (/ rem d) digits)
      (setq rem (mod rem d)))
    (concat (tl--int->radix int radix)
            "."
            (if digits
                (apply #'string
                       (mapcar (lambda (digit) (aref tl--radix-digits digit))
                               (nreverse digits)))
              "0"))))

(defun tl--bit-length (n)
  "Return the number of bits in the non-negative integer N."
  (let ((len 0))
    (while (> n 0)
      (setq n (ash n -1)
            len (1+ len)))
    len))

(defun tl--radix-exponent (n d radix)
  "Return floor(log_RADIX (N/D)) for positive exact integers N and D."
  (if (>= n d)
      (let ((e 0)
            (scaled (* d radix)))
        (while (>= n scaled)
          (setq scaled (* scaled radix)
                e (1+ e)))
        e)
    (let ((e 0)
          (scaled n))
      (while (< scaled d)
        (setq scaled (* scaled radix)
              e (1- e)))
      e)))

(defun tl--radix-candidate-string (q e radix)
  "Render Q times RADIX^E in RADIX for the reader to check.
Q is a positive integer and E is the exponent of its leading digit.
An exponent marker is used only where `e' is not itself a digit."
  (let ((digits (tl--int->radix q radix)))
    (if (<= radix 14)
        (concat (substring digits 0 1)
                (if (> (length digits) 1)
                    (concat "." (substring digits 1))
                  "")
                "e" (tl--int->radix e radix))
      (tl--format-real-digits nil digits e radix))))

(defun tl--fraction->shortest-radix (n d radix x)
  "Return the shortest `(DIGITS . E)' for X = N/D in RADIX.
The digits are the fewest significant digits whose RADIX-ary value,
read back by this reader, is exactly X.  Both neighbours of the
truncation are tried, so a value sitting at a rounding boundary still
gets the side that reproduces it.  X must be the positive double whose
exact value is N/D."
  (let* ((e (tl--radix-exponent n d radix))
         (k 1)
         (found nil))
    ;; Dragon4 moves the exponent up when X's rounding interval reaches
    ;; the next power of the radix; the one-digit result is then that
    ;; power, and Chez prefers it to the truncation just below it.  This
    ;; happens for the smallest subnormals, where half an ulp is a large
    ;; fraction of X, so try `1' at E+1 first and let the reader decide.
    (let ((parsed (termlisp--string->number
                   (tl--radix-candidate-string 1 (1+ e) radix) radix)))
      (when (and (floatp parsed) (= parsed x))
        (setq found (cons "1" (1+ e)))))
    (while (and (not found) (<= k 1200))
      (let* ((shift (- (1+ e) k))
             (num (if (>= shift 0)
                      n
                    (* n (expt radix (- shift)))))
             (den (if (>= shift 0)
                      (* d (expt radix shift))
                    d))
             (q (/ num den)))
        (dolist (candidate (if (< (* 2 (- num (* q den))) den)
                              (list q (1+ q))
                            (list (1+ q) q)))
          (unless found
            (let* ((digits (tl--int->radix candidate radix))
                   (ce (+ shift (1- (length digits))))
                   (s (tl--radix-candidate-string candidate ce radix))
                   (parsed (termlisp--string->number s radix)))
              (when (and (floatp parsed) (= parsed x))
                (setq found (cons (replace-regexp-in-string
                                   "0+\\'" "" digits)
                                  ce)))))))
      (setq k (1+ k)))
    (or found (cons (tl--int->radix 1 radix) e))))

(defun tl--double->radix (x radix)
  "Render the finite double X in base RADIX.
The digits are the shortest form that reads back as X (exact for a
power-of-two base, whose expansion terminates); Chez's positional or
exponential spelling is then chosen from the leading exponent, which is
spelled in RADIX as well.  An integral value keeps a trailing `.0' when
it prints positionally."
  (cond ((or (isnan x) (= (abs x) 1.0e+INF)) (tl--double->string x))
        ((= radix 10) (tl--double->string x))
        ((tl--negative-zero-p x) "-0.0")
        ((zerop x) "0.0")
        (t
         (let* ((f (tl--bigfloat->exact (tl--double->bigfloat x)))
                (n (if (integerp f) f (nth 1 f)))
                (d (if (integerp f) 1 (nth 2 f)))
                (neg (< n 0))
                (n (abs n))
                (parts (if (tl--power-of-two-radix-p radix)
                           (tl--float-parts-from-string
                            (tl--fraction->positional n d radix))
                         (tl--fraction->shortest-radix n d radix (abs x))))
                (text (tl--format-real-digits neg (car parts) (cdr parts)
                                             radix))
                (m (tl--double-significand-width x)))
           (concat text
                   (if (and (> m 0) (< m 53))
                       (concat "|" (number-to-string m))
                     ""))))))

(defun tl--real->string (x &optional radix precision)
  "Render the real number X in R6RS notation, optionally in base RADIX.
When PRECISION is non-nil, an inexact real spells an explicit mantissa
width of at least PRECISION, as `number->string' does."
  (setq radix (or radix 10))
  (cond ((integerp x) (tl--int->radix x radix))
        ((tl-fraction-p x)
         (if (= radix 10)
             (format "%d/%d" (nth 1 x) (nth 2 x))
           (concat (tl--int->radix (nth 1 x) radix)
                   "/" (tl--int->radix (nth 2 x) radix))))
        ((tl-bigfloat-p x)
         ;; A bigfloat is a decimal value; base ten is its own spelling.
         (let ((s (tl-bigfloat->string x)))
           (if precision
               (concat s "|" (number-to-string precision))
             s)))
        ((floatp x)
         (if precision
             (tl--double->string-with-precision x precision)
           (tl--double->radix x radix)))
        (t (format "%S" x))))

(defun tl--imag-suffix (s)
  "Turn the rendered imaginary part S into the `+2i'/`-2i' suffix."
  (cond ((equal s "1") "+i")
        ((equal s "-1") "-i")
        ((or (string-prefix-p "+" s) (string-prefix-p "-" s))
         (concat s "i"))
        (t (concat "+" s "i"))))

(defun tl-complex->string (x &optional radix precision)
  "Render the complex number X in R6RS notation, optionally in base RADIX.
A non-zero imaginary part is written with `i', a unit part as `+i' or
`-i', and an exact-zero imaginary part leaves the real value alone.
PRECISION, when given, adds a mantissa width to every inexact part."
  (setq radix (or radix 10))
  (let ((re (nth 1 x))
        (im (nth 2 x)))
    (cond
     ((tl--exact-zero-p im) (tl--real->string re radix precision))
     ((tl--exact-zero-p re)
      (let ((s (tl--real->string im radix precision)))
        (cond ((equal s "1") "+i")
              ((equal s "-1") "-i")
              ((string-prefix-p "-" s) (concat "0" s "i"))
              (t (concat "0+" s "i")))))
     (t
      (concat (tl--real->string re radix precision)
              (tl--imag-suffix (tl--real->string im radix precision)))))))

(add-to-list 'tl-value-printers (cons #'tl-fraction-p #'tl--real->string))
(add-to-list 'tl-value-printers (cons #'tl-complex-p #'tl-complex->string))
;; Native doubles render in R6RS notation too: Elisp's own `%s' spells
;; the special values `1.0e+INF' and `0.0e+NaN', with exponent forms the
;; standard grammar does not accept.
(add-to-list 'tl-value-printers (cons #'floatp #'tl--double->string))

(defun tl--rational-components (x)
  "Return the numerator and denominator of the real number X.
The answer is `(NUMERATOR . DENOMINATOR)' with both parts exact
integers and the denominator positive."
  (cond ((integerp x) (cons x 1))
        ((tl-fraction-p x) (cons (nth 1 x) (nth 2 x)))
        ((or (floatp x) (tl-bigfloat-p x))
         (let ((e (tl--num->exact x)))
           (if (integerp e)
               (cons e 1)
             (cons (nth 1 e) (nth 2 e)))))
        (t (signal 'termlisp-type-error
                   (list (format "Expected a rational number, got %s" (tl-value->message x)))))))

(defun tl--check-rational (x name)
  "Signal unless X is rational; NAME names the caller in the message."
  (unless (tl-num-rational-p x)
    (signal 'termlisp-eval-error
            (list (format "%s expects a rational number, got %s" name (tl-value->message x))))))

(defun tl-num-numerator (x)
  "Return the numerator of the rational number X.
The result is inexact when X is inexact, as R6RS specifies."
  (when (and (tl-complex-p x) (not (tl--exact-zero-p (nth 2 x))))
    (signal 'termlisp-eval-error
            (list (format "numerator expects a real number, got %s" (tl-value->message x)))))
  (let* ((x (if (tl-complex-p x) (nth 1 x) x))
         (n (car (progn (tl--check-rational x 'numerator)
                        (tl--rational-components x)))))
    (if (tl-num-inexact-p x) (float n) n)))

(defun tl-num-denominator (x)
  "Return the denominator of the rational number X.
The result is inexact when X is inexact, as R6RS specifies."
  (when (and (tl-complex-p x) (not (tl--exact-zero-p (nth 2 x))))
    (signal 'termlisp-eval-error
            (list (format "denominator expects a real number, got %s" (tl-value->message x)))))
  (let* ((x (if (tl-complex-p x) (nth 1 x) x))
         (d (cdr (progn (tl--check-rational x 'denominator)
                        (tl--rational-components x)))))
    (if (tl-num-inexact-p x) (float d) d)))

(defun tl-num-magnitude (x)
  "Return the magnitude (absolute value) of the number X."
  (cond
   ((tl-complex-p x)
    ;; The magnitude of a complex is the square root of the sum of the
    ;; squared parts, so an exact Pythagorean triple stays exact and any
    ;; other value follows `sqrt's exactness rule.
    (tl-num-sqrt (tl-num-add (tl-num-mul (nth 1 x) (nth 1 x))
                             (tl-num-mul (nth 2 x) (nth 2 x)))))
   ((tl--special-float-p x) (abs x))
   ((tl-fraction-p x) (tl-calc-pure nil (math-abs x)))
   ((tl-bigfloat-p x) (tl-calc-pure nil (math-abs x)))
   ((numberp x) (abs x))
   (t (signal 'termlisp-type-error
              (list (format "magnitude expects a number, got %s" (tl-value->message x)))))))

(defun tl--negative-zero-p (x)
  "Return non-nil when X is a native double with the sign bit set.
`-0.0' compares equal to `0.0', so the sign has to be read off the
printed form."
  (and (floatp x) (zerop x) (string-prefix-p "-" (format "%s" x))))

(defun tl-num-angle (x)
  "Return the angle of the number X in radians."
  (cond ((tl-complex-p x)
         (atan (tl--num->double (nth 2 x))
               (tl--num->double (nth 1 x))))
        ((tl--exact-zero-p x)
         (signal 'termlisp-eval-error '("angle is undefined for exact zero")))
        ((tl-num-real-p x)
         (cond ((tl--nan-p x) x)
               ((and (tl--infinite-p x) (< x 0)) (atan 0.0 -1.0))
               ((and (tl--infinite-p x) (> x 0)) 0)
               ((tl--negative-zero-p x) (atan 0.0 -1.0))
               ((< (tl--num->double x) 0) (atan 0.0 -1.0))
               (t 0)))
        (t (signal 'termlisp-type-error
                   (list (format "angle expects a number, got %s" (tl-value->message x)))))))

(defun tl--real-sinh (x) (/ (- (exp x) (exp (- x))) 2.0))
(defun tl--real-cosh (x) (/ (+ (exp x) (exp (- x))) 2.0))

(defun tl-num-exp (x)
  "Return e raised to the power X.
An exact zero answers the exact one; a complex argument follows
Euler's formula and every other case is the inexact exponential."
  (cond
   ((tl-complex-p x)
    (let* ((a (tl--num->double (nth 1 x)))
           (b (tl--num->double (nth 2 x)))
           (r (exp a)))
      (tl-complex (* r (cos b)) (* r (sin b)))))
   ((tl--exact-zero-p x) 1)
   ((tl-num-exact-p x) (exp (tl--num->double x)))
   (t (exp x))))

(defun tl-num-log (x)
  "Return the natural logarithm of X.
The principal value is complex for a negative or complex argument; an
exact one answers the exact zero, and a zero is a domain error."
  (cond
   ((tl-complex-p x)
    (let* ((re (tl--num->double (nth 1 x)))
           (im (tl--num->double (nth 2 x)))
           (mag (sqrt (+ (* re re) (* im im)))))
      (tl-complex (log mag) (atan im re))))
   ((tl--exact-zero-p x)
    (signal 'termlisp-eval-error '("log is undefined for zero")))
   ((and (tl-num-exact-p x) (tl-num-equal-p x 1)) 0)
   ((and (numberp x) (zerop x)) (log x))
   ((tl--nan-p x) x)
   ((and (numberp x) (tl--infinite-p x) (< x 0))
    (tl-complex (log (- x)) (atan 0.0 -1.0)))
   ((and (numberp x) (tl--infinite-p x)) x)
   ((tl-num-less-p x 0)
    (tl-complex (log (- (tl--num->double x))) (atan 0.0 -1.0)))
   (t (log (tl--num->double x)))))

(defun tl-num-sin (x)
  "Return the sine of X, exact at an exact zero."
  (cond
   ((tl-complex-p x)
    (let ((a (tl--num->double (nth 1 x)))
          (b (tl--num->double (nth 2 x))))
      (tl-complex (* (sin a) (tl--real-cosh b))
                  (* (cos a) (tl--real-sinh b)))))
   ((tl--exact-zero-p x) 0)
   (t (sin (tl--num->double x)))))

(defun tl-num-cos (x)
  "Return the cosine of X, exact one at an exact zero."
  (cond
   ((tl-complex-p x)
    (let ((a (tl--num->double (nth 1 x)))
          (b (tl--num->double (nth 2 x))))
      (tl-complex (* (cos a) (tl--real-cosh b))
                  (- (* (sin a) (tl--real-sinh b))))))
   ((tl--exact-zero-p x) 1)
   (t (cos (tl--num->double x)))))

(defun tl-num-tan (x)
  "Return the tangent of X, exact zero at an exact zero."
  (cond
   ((tl-complex-p x) (tl-num-div (tl-num-sin x) (tl-num-cos x)))
   ((tl--exact-zero-p x) 0)
   (t (tan (tl--num->double x)))))

(defun tl--principal-pi () (atan 0.0 -1.0))

(defun tl-num-asin (x)
  "Return the principal arcsine of X."
  (cond
   ((tl-complex-p x)
    (let* ((iz (tl-complex (- (nth 2 x)) (nth 1 x)))
           (s (tl-num-sqrt (tl-num-sub 1 (tl-num-mul x x))))
           (l (tl-num-log (tl-num-add iz s))))
      ;; -i * L is (imag L, -real L).
      (tl-complex (tl-num-imag-part l) (tl-num-neg (tl-num-real-part l)))))
   ((tl--exact-zero-p x) 0)
   ((and (numberp x) (tl--nan-p x)) x)
   ((and (numberp x) (tl--infinite-p x))
    (tl-complex (if (> x 0) (/ (tl--principal-pi) 2)
                    (- (/ (tl--principal-pi) 2)))
                (if (> x 0) (- x) (- x))))
   ((and (tl-num-real-p x) (<= (abs (tl--num->double x)) 1.0))
    (asin (tl--num->double x)))
   (t
    (let* ((d (tl--num->double x))
           (a (abs d))
           (r (log (+ a (sqrt (- (* a a) 1.0)))))
           (half (/ (tl--principal-pi) 2)))
      (if (> d 0)
          (tl-complex half (- r))
        (tl-complex (- half) r))))))

(defun tl-num-acos (x)
  "Return the principal arccosine of X."
  (cond
   ((and (tl-num-exact-p x) (tl-num-equal-p x 1)) 0)
   ((tl-complex-p x)
    (tl-num-sub (/ (tl--principal-pi) 2) (tl-num-asin x)))
   ((and (numberp x) (tl--nan-p x)) x)
   ((and (numberp x) (tl--infinite-p x))
    (tl-complex 0.0 (- x)))
   ((< (tl--num->double x) -1.0)
    (let* ((a (- (tl--num->double x)))
           (r (log (+ a (sqrt (- (* a a) 1.0))))))
      (tl-complex (tl--principal-pi) (- r))))
   ((> (tl--num->double x) 1.0)
    (let* ((a (tl--num->double x))
           (r (log (+ a (sqrt (- (* a a) 1.0))))))
      (tl-complex 0.0 r)))
   (t (acos (tl--num->double x)))))

(defun tl-num-atan (y &optional x)
  "Return the principal arctangent of Y, or of Y/X with two arguments."
  (if (null x)
      (cond
       ((tl-complex-p y)
        (let* ((iy (tl-complex (- (nth 2 y)) (nth 1 y)))
               (l1 (tl-num-log (tl-num-sub 1 iy)))
               (l2 (tl-num-log (tl-num-add 1 iy)))
               (d (tl-num-sub l1 l2)))
          ;; (i/2) * D is (-imag D / 2, real D / 2).
          (tl-complex (/ (tl-num-neg (tl-num-imag-part d)) 2)
                      (/ (tl-num-real-part d) 2))))
       ((tl--exact-zero-p y) 0)
       ((and (numberp y) (tl--nan-p y)) y)
       (t (atan (tl--num->double y))))
    (cond
     ((or (tl-complex-p y) (tl-complex-p x))
      (signal 'termlisp-eval-error
              '("atan with two arguments requires real numbers")))
     ((or (and (numberp y) (tl--nan-p y)) (and (numberp x) (tl--nan-p x)))
      0.0e+NaN)
     (t (atan (tl--num->double y) (tl--num->double x))))))


(defun tl-num-exact (x)
  "Return X as an exact number.
A finite double or bigfloat becomes the exact fraction of its value; a
complex number converts both parts."
  (cond ((integerp x) x)
        ((tl-fraction-p x) x)
        ((floatp x) (tl--bigfloat->exact (tl--double->bigfloat x)))
        ((tl-bigfloat-p x) (tl--bigfloat->exact x))
        ((tl-complex-p x)
         (tl-complex (tl-num-exact (nth 1 x))
                     (tl-num-exact (nth 2 x))))
        (t (signal 'termlisp-type-error
                   (list (format "exact expects a number, got %s" (tl-value->message x)))))))

(defun tl-num-inexact (x)
  "Return X as an inexact number.
An exact integer or fraction becomes a double; a complex number
converts both parts."
  (cond ((floatp x) x)
        ((tl-bigfloat-p x) x)
        ((integerp x) (float x))
        ((tl-fraction-p x) (/ (float (nth 1 x)) (float (nth 2 x))))
        ((tl-complex-p x)
         (tl-complex (tl-num-inexact (nth 1 x))
                     (tl-num-inexact (nth 2 x))))
        (t (signal 'termlisp-type-error
                   (list (format "inexact expects a number, got %s" (tl-value->message x)))))))

(defun tl-num-make-polar (mag ang)
  "Return the complex number with magnitude MAG and angle ANG.
An exact-zero angle leaves the magnitude alone, and an exact-zero
magnitude is zero whatever the angle; every other case is the principal
value `MAG * (cos ANG + i sin ANG)' computed as IEEE doubles."
  (cond
   ((tl--exact-zero-p ang) mag)
   ((tl--exact-zero-p mag) mag)
   (t
    (let* ((m (tl--num->double mag))
           (a (tl--num->double ang))
           (re (* m (cos a)))
           (im (* m (sin a))))
      (tl-complex re im)))))

;;;; R6RS-style arithmetic helpers

(defun tl-num-neg (x)
  "Return the negation of X."
  (cond ((tl-complex-p x)
         (tl-complex (tl-num-neg (nth 1 x)) (tl-num-neg (nth 2 x))))
        ((tl-exact-number-p x)
         (tl-calc-pure nil (math-neg (tl--to-calc x))))
        ((numberp x) (- x))
        (t (signal 'termlisp-type-error
                   (list (format "Negation expects a number, got %s" (tl-value->message x)))))))

(defun tl-num-equal-p (a b)
  "Return non-nil when A and B are numerically equal.
The comparison crosses integer, fraction, double, bigfloat and complex
representations by value, so 1 and 1.0 are equal.  A NaN is equal to
nothing, itself included."
  (when (or (not (tl-num-number-p a)) (not (tl-num-number-p b)))
    (signal 'termlisp-type-error
            (list (format "Numeric equality expects numbers, got %s and %s"
                          (tl-value->message a) (tl-value->message b)))))
  (cond
   ((or (tl-complex-p a) (tl-complex-p b))
    (and (tl-num-equal-p (tl-num-real-part a) (tl-num-real-part b))
         (tl-num-equal-p (tl-num-imag-part a) (tl-num-imag-part b))))
   ((or (tl--nan-p a) (tl--nan-p b)) nil)
   ((and (numberp a) (numberp b)) (= a b))
   ((or (tl--special-float-p a) (tl--special-float-p b))
    (= (tl--num->double a) (tl--num->double b)))
   (t (tl-calc-pure nil
        (math-equal (tl--num->exact a) (tl--num->exact b))))))

(defun tl--float-integral (n x)
  "Return integer N as a double, keeping X's sign for a zero result.
R6RS gives an inexact value to an inexact argument, and a negative input
that rounds to zero yields `-0.0'."
  (let ((v (float n)))
    (if (and (zerop v) (< x 0.0)) -0.0 v)))

(defun tl-num-floor (x)
  "Return the largest integer no greater than X.
An inexact argument yields an inexact result, as R6RS requires."
  (cond ((integerp x) x)
        ((and (floatp x) (or (tl--special-float-p x) (zerop x))) x)
        ((floatp x) (tl--float-integral (floor x) x))
        ((tl-fraction-p x) (tl-calc-pure nil (math-floor x)))
        ((tl-bigfloat-p x) (tl-calc-pure nil (math-floor x)))
        (t (signal 'termlisp-type-error
                   (list (format "floor expects a real number, got %s" (tl-value->message x)))))))

(defun tl-num-ceiling (x)
  "Return the smallest integer no less than X.
An inexact argument yields an inexact result, as R6RS requires."
  (cond ((integerp x) x)
        ((and (floatp x) (or (tl--special-float-p x) (zerop x))) x)
        ((floatp x) (tl--float-integral (ceiling x) x))
        ((tl-fraction-p x) (tl-calc-pure nil (math-ceiling x)))
        ((tl-bigfloat-p x) (tl-calc-pure nil (math-ceiling x)))
        (t (signal 'termlisp-type-error
                   (list (format "ceiling expects a real number, got %s" (tl-value->message x)))))))

(defun tl-num-truncate (x)
  "Return X truncated toward zero.
An inexact argument yields an inexact result, as R6RS requires."
  (cond ((integerp x) x)
        ((and (floatp x) (or (tl--special-float-p x) (zerop x))) x)
        ((floatp x) (tl--float-integral (truncate x) x))
        ((tl-fraction-p x) (tl-calc-pure nil (math-trunc x)))
        ((tl-bigfloat-p x) (tl-calc-pure nil (math-trunc x)))
        (t (signal 'termlisp-type-error
                   (list (format "truncate expects a real number, got %s" (tl-value->message x)))))))

(defun tl--round-fraction (n d)
  "Round the exact fraction N/D to the nearest integer, halves to even."
  (let* ((q (floor n d))
         (r (- n (* q d)))
         (twice (* 2 r)))
    (cond ((< twice d) q)
          ((> twice d) (1+ q))
          ((zerop (mod q 2)) q)
          (t (1+ q)))))

(defun tl-num-round (x)
  "Return X rounded to the nearest integer, halves to even.
An inexact argument yields an inexact result, as R6RS requires."
  (cond ((integerp x) x)
        ((and (floatp x) (or (tl--special-float-p x) (zerop x))) x)
        ((floatp x) (tl--float-integral (round x) x))
        ((tl-fraction-p x) (tl--round-fraction (nth 1 x) (nth 2 x)))
        ((tl-bigfloat-p x) (tl-calc-pure nil (math-round x)))
        (t (signal 'termlisp-type-error
                   (list (format "round expects a real number, got %s" (tl-value->message x)))))))

(defun tl--integer-sqrt (n)
  "Return the integer square root of the non-negative integer N."
  (if (< n 2)
      n
    (let ((x n) (y (/ (+ n 1) 2)))
      (while (< y x)
        (setq x y y (/ (+ x (/ n x)) 2)))
      x)))

(defun tl--exact-sqrt (x)
  "Return the exact square root of the non-negative exact number X, or nil."
  (let* ((n (if (integerp x) x (nth 1 x)))
         (d (if (integerp x) 1 (nth 2 x)))
         (sn (tl--integer-sqrt n))
         (sd (tl--integer-sqrt d)))
    (when (and (= (* sn sn) n) (= (* sd sd) d))
      (tl-fraction sn sd))))

(defun tl--special-complex-p (x)
  "Return non-nil when X is a complex number with a non-finite part."
  (and (tl-complex-p x)
       (or (tl--special-float-p (nth 1 x))
           (tl--special-float-p (nth 2 x)))))

(defun tl--complex-power (a b)
  "Compute the principal value of real A raised to real B as a complex."
  (let* ((da (tl--num->double a))
         (db (tl--num->double b))
         (r (expt (abs da) db))
         (theta (* db (atan 0.0 -1.0))))
    (tl-complex (* r (cos theta)) (* r (sin theta)))))

(defun tl--exact-complex-sqrt (re im)
  "Return the exact square root of RE+IMi, or nil when it is irrational."
  (let* ((sum (tl-num-add (tl-num-mul re re) (tl-num-mul im im)))
         (r (tl--exact-sqrt sum)))
    (when r
      (let ((sr (tl--exact-sqrt (tl-num-div (tl-num-add r re) 2)))
            (si (tl--exact-sqrt (tl-num-div (tl-num-sub r re) 2))))
        (when (and sr si)
          (tl-complex sr (if (tl-num-less-p im 0) (tl-num-neg si) si)))))))

(defun tl--complex-sqrt (re im)
  "Return the principal square root of the inexact complex RE+IMi."
  (let* ((dr (tl--num->double re))
         (di (tl--num->double im))
         (r (sqrt (+ (* dr dr) (* di di))))
         (sr (sqrt (/ (+ r dr) 2.0)))
         (si (sqrt (/ (- r dr) 2.0))))
    (tl-complex sr (if (< di 0) (- si) si))))

(defun tl-num-sqrt (x)
  "Return the principal square root of the number X.
An exact square stays exact, a negative argument answers the principal
complex root, and the IEEE special values follow the standard: the root
of `+inf.0' is itself and the root of `-inf.0' is `0.0+inf.0i'."
  (cond
   ((tl-complex-p x)
    (let ((re (nth 1 x)) (im (nth 2 x)))
      (cond
       ((tl--exact-zero-p im) (tl-num-sqrt re))
       ((and (tl-num-exact-p re) (tl-num-exact-p im))
        (or (tl--exact-complex-sqrt re im)
            (tl--complex-sqrt re im)))
       (t (tl--complex-sqrt re im)))))
   ((tl--nan-p x) x)
   ((tl--infinite-p x)
    (if (> x 0) x (tl-complex 0.0 (- x))))
   ((and (floatp x) (zerop x)) x)
   ((tl--exact-zero-p x) x)
   ((and (tl-num-exact-p x) (not (tl-num-less-p x 0)))
    (or (tl--exact-sqrt x) (sqrt (tl--num->double x))))
   ((and (tl-num-exact-p x) (tl-num-less-p x 0))
    (let* ((pos (tl-num-neg x))
           (exact (tl--exact-sqrt pos)))
      (if exact
          (tl-complex 0 exact)
        (tl-complex 0.0 (sqrt (tl--num->double pos))))))
   ((tl-num-less-p x 0)
    (tl-complex 0.0 (sqrt (- (tl--num->double x)))))
   (t (sqrt (tl--num->double x)))))

(defun tl--real-expt (a b)
  "Return real A raised to real B, keeping exactness where R6RS does."
  (let ((da (tl--num->double a))
        (db (tl--num->double b))
        (half (list 'frac 1 2)))
    (cond
     ;; One is its own power whatever the exponent does, and the answer
     ;; keeps the base's exactness.
     ((tl-num-equal-p a 1) (if (tl-num-exact-p a) 1 1.0))
     ;; Zero times a NaN is a NaN, but zero to a positive power is the
     ;; zero itself (exact zero stays exact).  An exact zero raised to a
     ;; negative power is the division-by-zero the standard forbids.
     ((tl--exact-zero-p a)
      (cond ((tl--nan-p b) (* a b))
            ((tl-num-less-p b 0)
             (signal 'termlisp-eval-error '("Division by zero")))
            (t a)))
     ((and (numberp a) (zerop a))
      (cond ((tl--nan-p b) 0.0e+NaN)
            (t (expt da db))))
     ;; Half powers are square roots, exact or not.
     ((and (tl-num-exact-p b) (equal b half)) (tl-num-sqrt a))
     ((and (tl-num-inexact-p b) (= db 0.5)) (tl-num-inexact (tl-num-sqrt a)))
     ((and (< da 0) (not (tl-num-integer-p b)))
      (tl--complex-power a b))
     (t (expt da db)))))

(defun tl-num-expt (a b)
  "Return A raised to the power B.
A non-negative integer exponent stays exact and native; any other
combination that needs the tower goes through Calc, so a negative
exponent of an exact integer is an exact fraction.  Special values
follow the IEEE rules R6RS adopts, and a fractional power of a negative
real answers the principal complex value."
  (cond
   ((tl--exact-zero-p b) 1)
   ((and (tl--inexact-zero-p b) (tl-num-number-p b)) 1.0)
   ((or (tl-complex-p a) (tl-complex-p b))
    (if (or (tl--special-complex-p a) (tl--special-complex-p b))
        (tl-complex 0.0e+NaN 0.0e+NaN)
      (tl-calc-pure nil (math-pow (tl--to-calc a) (tl--to-calc b)))))
   ((and (tl-num-integer-p b) (not (tl-num-exact-p b)))
    (tl--real-expt a b))
   ((and (tl-num-integer-p b) (tl-num-exact-p b))
    (let ((n (tl--integer-value b 'expt)))
      (cond
       ((and (tl-num-exact-p a) (>= n 0))
        (if (integerp a)
            (expt a n)
          (tl-calc-pure nil (math-pow (tl--to-calc a) n))))
       ((and (tl-num-exact-p a) (< n 0))
        (when (tl--exact-zero-p a)
          (signal 'termlisp-eval-error '("Division by zero")))
        (tl-calc-pure nil (math-pow (tl--to-calc a) n)))
       (t (tl--real-expt a b)))))
   (t (tl--real-expt a b))))

(defun tl--integer-value (x name)
  "Return the exact integer value of X, or signal naming NAME."
  (unless (tl-num-integer-p x)
    (signal 'termlisp-type-error
            (list (format "%s expects an integer, got %s" name (tl-value->message x)))))
  (let ((e (tl-num-exact x)))
    (cond ((integerp e) e)
          ((tl-fraction-p e) (nth 1 e))
          (t (signal 'termlisp-type-error
                     (list (format "%s expects an integer, got %s"
                                   name (tl-value->message x))))))))

(defun tl--simplest-rational (lo hi)
  "Return the simplest exact rational between LO and HI, inclusive."
  (cond ((tl-num-equal-p lo hi) lo)
        ((tl-num-less-p hi 0)
         (tl-num-neg (tl--simplest-rational (tl-num-neg hi) (tl-num-neg lo))))
        ((tl-num-less-p lo 0) 0)
        (t
         (let ((q (tl-num-floor lo)))
           (cond
            ((tl-num-equal-p lo q) q)
            ;; An integer lies strictly inside the interval: its floor is
            ;; the smallest one above LO.
            ((tl-num-less-p q (tl-num-floor hi)) (tl-num-add q 1))
            (t
             ;; No integer between the bounds, so recurse on the
             ;; reciprocals of the fractional parts.
             (tl-num-add
              q
              (tl-num-div
               1
               (tl--simplest-rational
                (tl-num-div 1 (tl-num-sub hi q))
                (tl-num-div 1 (tl-num-sub lo q)))))))))))

(defun tl-num-rationalize (x e)
  "Return the simplest rational within E of X, as R6RS defines it."
  (let ((xi (tl-num-inexact-p x))
        (ei (tl-num-inexact-p e)))
    (cond
     ((or (and (numberp x) (tl--nan-p x))
          (and (numberp e) (tl--nan-p e)))
      0.0e+NaN)
     ((and (numberp x) (tl--infinite-p x)) x)
     ((and (numberp e) (tl--infinite-p e))
      (if (or xi ei) 0.0 0))
     (t
      (let* ((cx (tl--to-exact x))
             (ce (tl--to-exact (if (tl-num-less-p e 0) (tl-num-neg e) e)))
             (lo (tl-num-sub cx ce))
             (hi (tl-num-add cx ce))
             (r (tl--simplest-rational lo hi)))
        (if (or xi ei) (tl-num-inexact r) r))))))

(defun tl-num-exact-integer-sqrt (n)
  "Return a two-element list of the integer square root of N and its remainder.
R6RS returns two values; term-lisp has no multiple values, so the pair
is returned as a `Cons' chain `(Cons ROOT (Cons REMAINDER Nil))'."
  (unless (and (tl-num-integer-p n) (tl-num-exact-p n))
    (signal 'termlisp-type-error
            (list (format "exact-integer-sqrt expects an exact integer, got %s"
                          (tl-value->message n)))))
  (let* ((n (tl--integer-value n 'exact-integer-sqrt))
         (root (tl--integer-sqrt n)))
    (tl-values-to-list (list root (- n (* root root))))))

;;;; Numeric string conversion

(defconst tl--radix-digits "0123456789abcdefghijklmnopqrstuvwxyz"
  "Digits used by `tl--int->radix'.")

(defun tl--int->radix (n radix)
  "Render the integer N in base RADIX (2 through 36)."
  (unless (and (integerp radix) (>= radix 2) (<= radix 36))
    (signal 'termlisp-eval-error
            (list (format "Radix must be an integer from 2 to 36, got %s"
                          (tl-value->message radix)))))
  (if (zerop n)
      "0"
    (let ((neg (< n 0))
          (n (abs n))
          (digits nil))
      (while (> n 0)
        (push (aref tl--radix-digits (mod n radix)) digits)
        (setq n (/ n radix)))
      (concat (if neg "-" "") (apply #'string digits)))))

(defun tl-num-number->string (x &optional radix precision)
  "Render the number X as a string, optionally in base RADIX.
When PRECISION is given, X must be inexact, RADIX must be ten, and each
inexact real part spells an explicit mantissa width, as R6RS's
three-argument `number->string' requires."
  (setq radix (or radix 10))
  (unless (and (integerp radix) (>= radix 2) (<= radix 36))
    (signal 'termlisp-eval-error
            (list (format "Radix must be an integer from 2 to 36, got %s"
                          (tl-value->message radix)))))
  (when precision
    (unless (and (integerp precision) (> precision 0))
      (signal 'termlisp-eval-error
              (list (format "Precision must be a positive exact integer, got %s"
                            (tl-value->message precision)))))
    (unless (= radix 10)
      (signal 'termlisp-eval-error
              (list (format "A precision is specified and radix %d is not 10"
                            radix))))
    (unless (tl-num-inexact-p x)
      (signal 'termlisp-eval-error
              (list (format "A precision is specified and %s is not inexact"
                            (tl-value->message x))))))
  (cond ((tl-complex-p x) (tl-complex->string x radix precision))
        ((tl-fraction-p x) (tl--real->string x radix precision))
        ((tl-bigfloat-p x) (tl--real->string x radix precision))
        ((integerp x) (tl--int->radix x radix))
        ((floatp x) (tl--real->string x radix precision))
        (t (signal 'termlisp-type-error
                   (list (format "number->string expects a number, got %s"
                                 (tl-value->message x)))))))

(defun tl-num-string->number (s &optional radix)
  "Parse S as a number, returning `False' when it is not one.
The grammar is the reader's: integers, fractions, decimals, radix
prefixes (`#x', `#o', `#b', `#d', `#e', `#i'), the special values
(`+inf.0', `+nan.0'), and rectangular or polar complex numbers.  RADIX
defaults to ten."
  (setq radix (or radix 10))
  (unless (and (integerp radix) (>= radix 2) (<= radix 36))
    (signal 'termlisp-eval-error
            (list (format "Radix must be an integer from 2 to 36, got %s"
                          (tl-value->message radix)))))
  (let ((r (termlisp--string->number s radix)))
    (if (eq r 'termlisp--not-a-number) 'False r)))

;;;; Builtins

(defun tl--tower--arg (args name)
  "Check that ARGS holds exactly one argument, returning it.
NAME names the caller in the arity error.  The argument's type is left
to the caller, which is what distinguishes a predicate -- `number?' is
false of a string, not an error -- from an arithmetic operator."
  (tl-check-one-arg args name)
  (car args))

(defun tl--tower--one (args name)
  "Check that ARGS holds one number, returning it.  NAME names the caller."
  (let ((x (tl--tower--arg args name)))
    (unless (tl-num-number-p x)
      (signal 'termlisp-type-error
              (list (format "%s expects a number, got %s" name (tl-value->message x)))))
    x))

(defun tl--tower--numbers (args name)
  "Check that every element of ARGS is a tower number.
NAME names the caller in the first type error."
  (dolist (x args)
    (unless (tl-num-number-p x)
      (signal 'termlisp-type-error
              (list (format "%s expects numbers, got %s" name (tl-value->message x))))))
  args)

(defun tl--tower--two (args name)
  "Check that ARGS holds two numbers, returning them as a cons.
NAME names the caller."
  (unless (= (length args) 2)
    (signal 'termlisp-type-error
            (list (format "%s expects 2 arguments, got %d"
                          name (length args)))))
  (tl--tower--numbers args name)
  (cons (nth 0 args) (nth 1 args)))

(defun tl--tower--fold-left (args init op)
  "Fold ARGS left-associatively with binary OP, starting from INIT."
  (let ((acc init))
    (dolist (x args acc)
      (setq acc (funcall op acc x)))))

(defun tl--tower--chain (args name test)
  "Return `True' when TEST holds for every adjacent pair in ARGS.
NAME names the caller in arity and type errors; TEST is the two-operand
predicate.  Scheme's comparison operators need at least two operands."
  (tl--tower--numbers args name)
  (when (< (length args) 2)
    (signal 'termlisp-type-error
            (list (format "%s expects at least 2 arguments" name))))
  (let ((ok t)
        (rest args))
    (while (and ok (cdr rest))
      (unless (funcall test (car rest) (cadr rest))
        (setq ok nil))
      (setq rest (cdr rest)))
    (tl-bool ok)))

(defun tl--tower--real (args name)
  "Check that ARGS holds one real number, returning it.
NAME names the caller."
  (let ((x (tl--tower--one args name)))
    (unless (tl-num-real-p x)
      (signal 'termlisp-type-error
              (list (format "%s expects a real number, got %s" name (tl-value->message x)))))
    x))

;; Constructors and the existing Calc-facing names.
(tl-register-builtin
 'tl-fraction
 (lambda (args) (tl-fraction (nth 0 args) (nth 1 args))))
(tl-register-builtin
 'tl-complex
 (lambda (args) (tl-complex (nth 0 args) (nth 1 args))))
(tl-register-builtin
 'make-rational
 (lambda (args) (tl-fraction (nth 0 args) (nth 1 args))))
(tl-register-builtin
 'make-rectangular
 (lambda (args) (tl-complex (nth 0 args) (nth 1 args))))
(tl-register-builtin
 'make-polar
 (lambda (args) (tl-num-make-polar (nth 0 args) (nth 1 args))))
(tl-register-builtin
 'tl-num-add (lambda (args) (tl-num-add (nth 0 args) (nth 1 args))))
(tl-register-builtin
 'tl-num-sub (lambda (args) (tl-num-sub (nth 0 args) (nth 1 args))))
(tl-register-builtin
 'tl-num-mul (lambda (args) (tl-num-mul (nth 0 args) (nth 1 args))))
(tl-register-builtin
 'tl-num-div (lambda (args) (tl-num-div (nth 0 args) (nth 1 args))))
(tl-register-builtin
 'tl-num-quo (lambda (args) (tl-num-quo (nth 0 args) (nth 1 args))))
(tl-register-builtin
 'tl-num-zero? (lambda (args) (tl-bool (tl-num-zero-p (nth 0 args)))))
(tl-register-builtin
 'tl-num-less? (lambda (args) (tl-bool (tl-num-less-p (nth 0 args) (nth 1 args)))))
(tl-register-builtin
 'tl-bigfloat (lambda (args) (tl-bigfloat (nth 0 args) (nth 1 args))))

;; The ordinary arithmetic operators, now over the whole tower.  The
;; fixnum fast path is `tl-num-*' at the bottom of the file, so these
;; registrations only widen what the same names already accepted.
;; Scheme-style variadic arithmetic.  Two operands stay the common
;; case; the folds and chains make a first-class operator (`foldl + ...')
;; and a direct n-ary call agree.
(tl-register-builtin
 '+
 (lambda (args)
   (tl--tower--numbers args '+)
   (tl--tower--fold-left args 0 #'tl-num-add)))
(tl-register-builtin
 '-
 (lambda (args)
   (tl--tower--numbers args '-)
   (cond ((null args)
          (signal 'termlisp-type-error '("- expects at least one argument")))
         ((null (cdr args)) (tl-num-neg (car args)))
         (t (tl--tower--fold-left (cdr args) (car args) #'tl-num-sub)))))
(tl-register-builtin
 '*
 (lambda (args)
   (tl--tower--numbers args '*)
   (tl--tower--fold-left args 1 #'tl-num-mul)))
(tl-register-builtin
 '/
 (lambda (args)
   (tl--tower--numbers args '/)
   (cond ((null args)
          (signal 'termlisp-type-error '("/ expects at least one argument")))
         ((null (cdr args)) (tl-num-div 1 (car args)))
         (t (tl--tower--fold-left (cdr args) (car args) #'tl-num-div)))))
(tl-register-builtin
 '<
 (lambda (args)
   (tl--tower--chain args '< #'tl-num-less-p)))
(tl-register-builtin
 '<=
 (lambda (args)
   (tl--tower--chain args '<= #'tl-num-less-equal-p)))
(tl-register-builtin
 '>
 (lambda (args)
   (tl--tower--chain args '> #'tl-num-greater-p)))
(tl-register-builtin
 '>=
 (lambda (args)
   (tl--tower--chain args '>= #'tl-num-greater-equal-p)))
(tl-register-builtin
 'num-eq
 (lambda (args)
   (unless (= (length args) 2)
     (signal 'termlisp-type-error
             (list (format "num-eq expects 2 arguments, got %d"
                           (length args)))))
   (let ((a (nth 0 args))
         (b (nth 1 args)))
     (tl-bool (if (and (tl-num-number-p a) (tl-num-number-p b))
                  (tl-num-equal-p a b)
                (tl-value-equal a b #'tl-force-or-identity))))))
(tl-register-builtin
 'zero?
 (lambda (args)
   (tl-bool (tl-num-zero-p (tl--tower--one args 'zero?)))))
(tl-register-builtin
 'even?
 (lambda (args)
   (tl-bool (zerop (mod (tl--integer-value
                         (tl--tower--one args 'even?)
                         'even?)
                        2)))))
(tl-register-builtin
 'odd?
 (lambda (args)
   (tl-bool (not (zerop (mod (tl--integer-value
                              (tl--tower--one args 'odd?)
                              'odd?)
                             2))))))
(tl-register-builtin
 '^
 (lambda (args)
   (let ((p (tl--tower--two args '^)))
     (tl-num-expt (car p) (cdr p)))))
(tl-register-builtin
 'expt
 (lambda (args)
   (let ((p (tl--tower--two args 'expt)))
     (tl-num-expt (car p) (cdr p)))))
(tl-register-builtin
 'sqrt
 (lambda (args)
   (tl-num-sqrt (tl--tower--one args 'sqrt))))
(dolist (spec '((exp . tl-num-exp) (log . tl-num-log)
                (sin . tl-num-sin) (cos . tl-num-cos) (tan . tl-num-tan)
                (asin . tl-num-asin) (acos . tl-num-acos)))
  (let ((name (car spec))
        (fn (cdr spec)))
    (tl-register-builtin name
      (lambda (args) (funcall fn (tl--tower--one args name))))))
(tl-register-builtin
 'atan
 (lambda (args)
   (tl--tower--numbers args 'atan)
   (cond ((= (length args) 1) (tl-num-atan (nth 0 args)))
         ((= (length args) 2) (tl-num-atan (nth 0 args) (nth 1 args)))
         (t (signal 'termlisp-type-error
                    (list (format "atan expects 1 or 2 arguments, got %d"
                                  (length args))))))))
(tl-register-builtin
 'rationalize
 (lambda (args)
   (let ((p (tl--tower--two args 'rationalize)))
     (tl-num-rationalize (car p) (cdr p)))))
(tl-register-builtin
 'exact-integer-sqrt
 (lambda (args)
   (tl-num-exact-integer-sqrt (tl--tower--one args 'exact-integer-sqrt))))
(tl-register-builtin
 'floor
 (lambda (args) (tl-num-floor (tl--tower--real args 'floor))))
(tl-register-builtin
 'ceiling
 (lambda (args) (tl-num-ceiling (tl--tower--real args 'ceiling))))
(tl-register-builtin
 'round
 (lambda (args) (tl-num-round (tl--tower--real args 'round))))
(tl-register-builtin
 'truncate
 (lambda (args) (tl-num-truncate (tl--tower--real args 'truncate))))
;; `quo' is truncating integer division and `mod' floors; both keep
;; their native answers and gain the tower's exact operands.
(tl-register-builtin
 'quo
 (lambda (args)
   (let ((p (tl--tower--two args 'quo)))
     (when (tl-num-zero-p (cdr p))
       (signal 'termlisp-eval-error '("Division by zero")))
     (tl-num-quo (car p) (cdr p)))))
(tl-register-builtin
 'mod
 (lambda (args)
   (let ((p (tl--tower--two args 'mod)))
     (tl--floor-mod (car p) (cdr p)))))
(tl-register-builtin
 'cl-gcd
 (lambda (args)
   (let ((p (tl--tower--two args 'cl-gcd)))
     (tl-num-gcd2 (car p) (cdr p)))))
(tl-register-builtin
 'tl-lcm
 (lambda (args)
   (let ((p (tl--tower--two args 'lcm)))
     (tl-num-lcm2 (car p) (cdr p)))))
;; R6RS's `div' arranges a non-negative remainder; the prelude spells
;; `div' over this primitive.  `div0' centres the remainder on zero.
(tl-register-builtin
 'floor-div
 (lambda (args)
   (let ((p (tl--tower--two args 'floor-div)))
     (tl--floor-div (car p) (cdr p)))))
(tl-register-builtin
 'div0
 (lambda (args)
   (let ((p (tl--tower--two args 'div0)))
     (tl--div0 (car p) (cdr p)))))
(tl-register-builtin
 'mod0
 (lambda (args)
   (let ((p (tl--tower--two args 'mod0)))
     (tl--mod0 (car p) (cdr p)))))
(tl-register-builtin
 'div-and-mod
 (lambda (args)
   (let ((p (tl--tower--two args 'div-and-mod)))
     (tl-values-to-list (list (tl--floor-div (car p) (cdr p))
                              (tl--floor-mod (car p) (cdr p)))))))
(tl-register-builtin
 'div0-and-mod0
 (lambda (args)
   (let ((p (tl--tower--two args 'div0-and-mod0)))
     (tl-values-to-list (list (tl--div0 (car p) (cdr p))
                              (tl--mod0 (car p) (cdr p)))))))

;; R6RS predicates.
(tl-register-builtin
 'number?
 (lambda (args)
   (tl-bool (tl-num-number-p (tl--tower--arg args 'number?)))))
(tl-register-builtin
 'complex?
 (lambda (args)
   (tl-bool (tl-num-complex-p (tl--tower--arg args 'complex?)))))
(tl-register-builtin
 'real?
 (lambda (args)
   (tl-bool (tl-num-real-p (tl--tower--arg args 'real?)))))
(tl-register-builtin
 'rational?
 (lambda (args)
   (tl-bool (tl-num-rational-p (tl--tower--arg args 'rational?)))))
(tl-register-builtin
 'integer?
 (lambda (args)
   (tl-bool (tl-num-integer-p (tl--tower--arg args 'integer?)))))
(tl-register-builtin
 'exact?
 (lambda (args)
   (tl-bool (tl-num-exact-p (tl--tower--arg args 'exact?)))))
(tl-register-builtin
 'inexact?
 (lambda (args)
   (tl-bool (tl-num-inexact-p (tl--tower--arg args 'inexact?)))))
(tl-register-builtin
 'exact-integer?
 (lambda (args)
   (let ((x (tl--tower--arg args 'exact-integer?)))
     (tl-bool (and (tl-num-exact-p x) (tl-num-integer-p x))))))
(tl-register-builtin
 'real-valued?
 (lambda (args)
   (tl-bool (tl-num-real-valued-p (tl--tower--arg args 'real-valued?)))))
(tl-register-builtin
 'rational-valued?
 (lambda (args)
   (tl-bool (tl-num-rational-valued-p (tl--tower--arg args 'rational-valued?)))))
(tl-register-builtin
 'integer-valued?
 (lambda (args)
   (tl-bool (tl-num-integer-valued-p (tl--tower--arg args 'integer-valued?)))))
(tl-register-builtin
 'nan?
 (lambda (args)
   (let ((x (tl--tower--arg args 'nan?)))
     (cond ((not (tl-num-number-p x)) (tl-bool nil))
           ((not (tl-num-real-p x))
            (signal 'termlisp-type-error
                    (list (format "nan? expects a real number, got %s" (tl-value->message x)))))
           (t (tl-bool (tl--nan-p x)))))))
(tl-register-builtin
 'infinite?
 (lambda (args)
   (let ((x (tl--tower--arg args 'infinite?)))
     (cond ((not (tl-num-number-p x)) (tl-bool nil))
           ((not (tl-num-real-p x))
            (signal 'termlisp-type-error
                    (list (format "infinite? expects a real number, got %s" (tl-value->message x)))))
           (t (tl-bool (tl--infinite-p x)))))))
(tl-register-builtin
 'finite?
 (lambda (args)
   (let ((x (tl--tower--arg args 'finite?)))
     (cond ((not (tl-num-number-p x)) (tl-bool nil))
           ((not (tl-num-real-p x))
            (signal 'termlisp-type-error
                    (list (format "finite? expects a real number, got %s" (tl-value->message x)))))
           (t (tl-bool (not (tl--special-float-p x))))))))

;; R6RS accessors and conversions.
(tl-register-builtin
 'real-part
 (lambda (args) (tl-num-real-part (tl--tower--one args 'real-part))))
(tl-register-builtin
 'imag-part
 (lambda (args) (tl-num-imag-part (tl--tower--one args 'imag-part))))
(tl-register-builtin
 'numerator
 (lambda (args) (tl-num-numerator (tl--tower--one args 'numerator))))
(tl-register-builtin
 'denominator
 (lambda (args) (tl-num-denominator (tl--tower--one args 'denominator))))
(tl-register-builtin
 'magnitude
 (lambda (args) (tl-num-magnitude (tl--tower--one args 'magnitude))))
(tl-register-builtin
 'angle
 (lambda (args) (tl-num-angle (tl--tower--one args 'angle))))
(tl-register-builtin
 'exact
 (lambda (args) (tl-num-exact (tl--tower--one args 'exact))))
(tl-register-builtin
 'inexact
 (lambda (args) (tl-num-inexact (tl--tower--one args 'inexact))))
(tl-register-builtin
 'exact->inexact
 (lambda (args) (tl-num-inexact (tl--tower--one args 'exact->inexact))))
(tl-register-builtin
 'inexact->exact
 (lambda (args) (tl-num-exact (tl--tower--one args 'inexact->exact))))

;; R6RS integer division and number strings.
(tl-register-builtin
 'quotient
 (lambda (args)
   (let ((p (tl--tower--two args 'quotient)))
     (when (tl-num-zero-p (cdr p))
       (signal 'termlisp-eval-error '("Division by zero")))
     (tl-num-quo (car p) (cdr p)))))
(tl-register-builtin
 'remainder
 (lambda (args)
   (let ((p (tl--tower--two args 'remainder)))
     (when (tl-num-zero-p (cdr p))
       (signal 'termlisp-eval-error '("Division by zero")))
     (tl-num-sub (car p)
                 (tl-num-mul (cdr p) (tl-num-quo (car p) (cdr p)))))))
(tl-register-builtin
 'modulo
 (lambda (args)
   (let ((p (tl--tower--two args 'modulo)))
     (when (tl-num-zero-p (cdr p))
       (signal 'termlisp-eval-error '("Division by zero")))
     (tl-num-sub (car p)
                 (tl-num-mul (cdr p)
                             (tl-num-floor (tl-num-div (car p) (cdr p))))))))
(tl-register-builtin
 'number->string
 (lambda (args)
   (unless (memq (length args) '(1 2 3))
     (signal 'termlisp-type-error
             (list (format "number->string expects 1 to 3 arguments, got %d"
                           (length args)))))
   (tl-num-number->string (nth 0 args) (nth 1 args) (nth 2 args))))
(tl-register-builtin
 'string->number
 (lambda (args)
   (unless (memq (length args) '(1 2))
     (signal 'termlisp-type-error
             (list (format "string->number expects 1 or 2 arguments, got %d"
                           (length args)))))
   (unless (stringp (nth 0 args))
     (signal 'termlisp-type-error
             (list (format "string->number expects a string, got %s"
                           (tl-value->message (nth 0 args))))))
   (tl-num-string->number (nth 0 args) (nth 1 args))))

(provide 'termlisp-numeric)
;;; termlisp-numeric.el ends here
