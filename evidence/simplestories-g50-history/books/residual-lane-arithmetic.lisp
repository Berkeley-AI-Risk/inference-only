(in-package "SV")

(include-book "ssv-spec" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "kestrel/arithmetic-light/floor" :dir :system))
(local (include-book "kestrel/arithmetic-light/times" :dir :system))

(defund fq468-residual-mantissa-p (x)
  (and (integerp x) (acl2::ssv-i16-p x)))

(defund fq468-residual-exponent-p (x)
  (and (integerp x) (<= -32 x) (<= x 31)))

; The signed16 aligner cuts shifts above 15 to zero.
(defund fq468-residual-align (word distance)
  (if (< 15 distance) 0 (acl2::ssv-rne-shift word distance)))

(local
 (defthm fq468-residual-large-shift-rounds-to-zero
   (implies (and (fq468-residual-mantissa-p word) (integerp distance) (< 15 distance))
            (equal (acl2::ssv-rne-shift word distance) 0))
   :hints (("Goal"
            :use ((:instance acl2::floor-unique (acl2::i (abs word))
                             (acl2::j (expt 2 distance)) (acl2::n 0))
                  (:instance acl2::expt-is-increasing-for-base>1
                             (acl2::r 2) (acl2::i 16) (acl2::j distance)))
            :in-theory (e/d (fq468-residual-mantissa-p acl2::ssv-i16-p
                             acl2::ssv-rne-shift acl2::ssv-rne-div abs)
                            (floor expt acl2::floor-unique))
            :cases ((equal distance 16))))))

(defthm fq468-residual-alignment-agrees-with-the-reference-shift
  (implies (and (fq468-residual-mantissa-p word) (natp distance))
           (equal (fq468-residual-align word distance) (acl2::ssv-rne-shift word distance)))
  :hints (("Goal" :in-theory (e/d (fq468-residual-align) (acl2::ssv-rne-shift)))))

(local
 (defthm fq468-residual-floor-caps-dimensional-quotient
   (implies (and (natp magnitude) (posp divisor) (natp limit)
                 (<= magnitude (* divisor limit)))
            (<= (floor magnitude divisor) limit))
   :hints (("Goal"
            :use ((:instance acl2::*-of-floor-upper-bound
                             (acl2::i magnitude) (acl2::j divisor))
                  (:instance acl2::<-of-*-and-*-cancel
                             (acl2::x1 limit) (acl2::x2 (floor magnitude divisor))
                             (acl2::y divisor)))
            :in-theory (disable floor acl2::*-of-floor-upper-bound
                                acl2::<-of-*-and-*-cancel)))
   :rule-classes nil))

(local
 (defthm fq468-residual-rne-div-keeps-an-integer-bound
   (implies (and (integerp value) (posp divisor) (natp limit)
                 (<= (abs value) (* divisor limit)))
            (let ((result (acl2::ssv-rne-div value divisor)))
              (and (integerp result) (<= (- limit) result) (<= result limit))))
   :hints (("Goal"
            :use ((:instance fq468-residual-floor-caps-dimensional-quotient (magnitude (abs value)))
                  (:instance acl2::*-of-floor-upper-bound
                             (acl2::i (abs value)) (acl2::j divisor)))
            :in-theory (e/d (acl2::ssv-rne-div abs)
                            (floor oddp acl2::*-of-floor-upper-bound acl2::floor-minus-arg1-better
                             acl2::floor-of-*-same acl2::<-of-times-of-floor-and-same
                             acl2::floor-weak-monotone))
            :cases ((equal (floor (abs value) divisor) limit))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-residual-align-remains-a-legal-mantissa
   (implies (and (fq468-residual-mantissa-p word) (natp distance))
            (fq468-residual-mantissa-p (fq468-residual-align word distance)))
   :hints (("Goal"
            :use ((:instance fq468-residual-rne-div-keeps-an-integer-bound
                             (value word) (divisor (expt 2 distance)) (limit 32767)))
            :in-theory (e/d (fq468-residual-align fq468-residual-mantissa-p acl2::ssv-i16-p
                             acl2::ssv-rne-shift abs)
                            (fq468-residual-alignment-agrees-with-the-reference-shift
                             acl2::ssv-rne-div expt))
            :nonlinearp t))))

(defund fq468-residual-raw (hidden branch hidden-exp branch-exp)
  (let ((common (max hidden-exp branch-exp)))
    (+ (fq468-residual-align hidden (- common hidden-exp))
       (fq468-residual-align branch (- common branch-exp)))))

; The safety check examines a different value than the raw word sent to
; the vector normalizer. At exponent 31 there is no spare right shift.
(defund fq468-residual-safety-result (raw common)
  (if (< common 31) (acl2::ssv-rne-shift raw 1) raw))

(defthm fq468-residual-raw-is-the-exact-aligned-sum
  (implies (and (fq468-residual-mantissa-p hidden) (fq468-residual-mantissa-p branch)
                (fq468-residual-exponent-p hidden-exp) (fq468-residual-exponent-p branch-exp))
           (let ((common (max hidden-exp branch-exp)))
             (equal (fq468-residual-raw hidden branch hidden-exp branch-exp)
                    (+ (acl2::ssv-rne-shift hidden (- common hidden-exp))
                       (acl2::ssv-rne-shift branch (- common branch-exp))))))
  :hints (("Goal" :in-theory (e/d (fq468-residual-raw fq468-residual-exponent-p)
                                  (acl2::ssv-rne-shift))))
  :rule-classes nil)

(defthm fq468-residual-raw-sum-fits-without-truncation
  (implies (and (fq468-residual-mantissa-p hidden) (fq468-residual-mantissa-p branch)
                (fq468-residual-exponent-p hidden-exp) (fq468-residual-exponent-p branch-exp))
           (let ((raw (fq468-residual-raw hidden branch hidden-exp branch-exp)))
             (and (signed-byte-p 18 raw) (<= -65534 raw) (<= raw 65534))))
  :hints (("Goal"
           :use ((:instance fq468-residual-align-remains-a-legal-mantissa
                            (word hidden) (distance (- (max hidden-exp branch-exp) hidden-exp)))
                 (:instance fq468-residual-align-remains-a-legal-mantissa
                            (word branch) (distance (- (max hidden-exp branch-exp) branch-exp))))
           :in-theory (e/d (fq468-residual-raw fq468-residual-mantissa-p fq468-residual-exponent-p
                            acl2::ssv-i16-p signed-byte-p acl2::integer-range-p)
                           (fq468-residual-align-remains-a-legal-mantissa
                            fq468-residual-alignment-agrees-with-the-reference-shift))))
  :rule-classes nil)

(defthm fq468-residual-safety-shift-fits-below-exponent-31
  (implies (and (integerp raw) (<= -65534 raw) (<= raw 65534)
                (integerp common) (< common 31))
           (fq468-residual-mantissa-p (fq468-residual-safety-result raw common)))
  :hints (("Goal"
           :use ((:instance fq468-residual-rne-div-keeps-an-integer-bound
                            (value raw) (divisor 2) (limit 32767)))
           :in-theory (e/d (fq468-residual-safety-result fq468-residual-mantissa-p
                            acl2::ssv-i16-p acl2::ssv-rne-shift abs)
                           (acl2::ssv-rne-div))))
  :rule-classes nil)

(defthm fq468-residual-exponent-31-checks-the-unshifted-sum
  (implies (integerp raw)
           (equal (fq468-residual-mantissa-p (fq468-residual-safety-result raw 31))
                  (<= (abs raw) 32767)))
  :hints (("Goal" :in-theory (enable fq468-residual-safety-result fq468-residual-mantissa-p
                                    acl2::ssv-i16-p abs)))
  :rule-classes nil)
