(in-package "SV")

(include-book "ssv-spec" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "ihs/basic-definitions" :dir :system :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-rotary-symmetric-mantissa-p (x)
  (and (integerp x) (<= -32767 x) (<= x 32767)))

(defund fq468-rotary-accumulator0 (first second cosine sine)
  (- (* first cosine) (* second sine)))

(defund fq468-rotary-accumulator1 (first second cosine sine)
  (+ (* second cosine) (* first sine)))

; The raw output keeps the original source exponent. The lane checks the
; separately narrowed result before releasing the raw outputs.
(defund fq468-rotary-raw (accumulator)
  (acl2::ssv-rne-shift accumulator 15))

(defund fq468-rotary-narrow (raw exponent)
  (if (< exponent 31) (acl2::ssv-rne-shift raw 1) raw))

(defund fq468-rotary-round-bits (value shift)
  (let* ((magnitude (abs value))
         (quotient (logtail shift magnitude))
         (remainder (loghead shift magnitude))
         (half (expt 2 (1- shift)))
         (rounded (+ quotient (if (or (< half remainder)
                                      (and (equal remainder half) (logbitp 0 quotient)))
                                  1 0))))
    (if (< value 0) (- rounded) rounded)))

(local (defthm fq468-rotary-low-bit-is-odd
  (implies (integerp x) (equal (logbitp 0 x) (oddp x)))
  :hints (("Goal" :in-theory (enable logbitp floor)))))

(local (defthm fq468-rotary-round-split-recombines-the-magnitude
  (implies (and (natp shift) (integerp x))
           (equal (+ (loghead shift x) (* (expt 2 shift) (logtail shift x))) x))
  :hints (("Goal"
           :use ((:instance bitops::logapp-of-logtail (acl2::n shift) (acl2::x x)))
           :in-theory (e/d (logapp acl2::expt2)
                           (loghead logtail bitops::logapp-of-logtail))))))

(local (defthm fq468-rotary-low-bits-are-the-division-remainder
  (implies (and (natp shift) (integerp x))
           (equal (loghead shift x) (- x (* (expt 2 shift) (logtail shift x)))))
  :hints (("Goal" :use fq468-rotary-round-split-recombines-the-magnitude
           :in-theory (disable fq468-rotary-round-split-recombines-the-magnitude loghead logtail)))))

(defthm fq468-rotary-rounding-bits-implement-the-reference-shifts
  (implies (and (integerp value) (or (equal shift 15) (equal shift 1)))
           (equal (fq468-rotary-round-bits value shift) (acl2::ssv-rne-shift value shift)))
  :hints (("Goal"
           :in-theory (e/d (fq468-rotary-round-bits acl2::ssv-rne-shift acl2::ssv-rne-div
                            abs logtail acl2::ifloor acl2::expt2)
                           (loghead floor oddp))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-rotary-signed-product-limit
  (implies (and (fq468-rotary-symmetric-mantissa-p a) (signed-byte-p 16 b))
           (and (<= -1073709056 (* a b)) (<= (* a b) 1073709056)))
  :hints (("Goal"
           :in-theory (enable fq468-rotary-symmetric-mantissa-p signed-byte-p acl2::integer-range-p)
           :nonlinearp t))
  :rule-classes :linear))

(defthm fq468-rotary-products-and-accumulators-fit-the-guarded-lane
  (implies (and (fq468-rotary-symmetric-mantissa-p first) (fq468-rotary-symmetric-mantissa-p second)
                (signed-byte-p 16 cosine) (signed-byte-p 16 sine))
           (and (signed-byte-p 32 (* first cosine)) (signed-byte-p 32 (* second sine))
                (signed-byte-p 32 (* second cosine)) (signed-byte-p 32 (* first sine))
                (<= -2147418112 (fq468-rotary-accumulator0 first second cosine sine))
                (<= (fq468-rotary-accumulator0 first second cosine sine) 2147418112)
                (<= -2147418112 (fq468-rotary-accumulator1 first second cosine sine))
                (<= (fq468-rotary-accumulator1 first second cosine sine) 2147418112)))
  :hints (("Goal"
           :in-theory (enable fq468-rotary-accumulator0 fq468-rotary-accumulator1
                              fq468-rotary-symmetric-mantissa-p signed-byte-p acl2::integer-range-p)
           :use ((:instance fq468-rotary-signed-product-limit (a first) (b cosine))
                 (:instance fq468-rotary-signed-product-limit (a second) (b sine))
                 (:instance fq468-rotary-signed-product-limit (a second) (b cosine))
                 (:instance fq468-rotary-signed-product-limit (a first) (b sine)))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-rotary-rounded-magnitude-respects-an-exact-integer-bound
  (implies (and (integerp value) (natp cap) (or (equal shift 15) (equal shift 1))
                (<= (abs value) (* (expt 2 shift) cap)))
           (and (<= (- cap) (fq468-rotary-round-bits value shift))
                (<= (fq468-rotary-round-bits value shift) cap)))
  :hints (("Goal"
           :use ((:instance fq468-rotary-round-split-recombines-the-magnitude (x (abs value))))
           :in-theory (e/d (fq468-rotary-round-bits abs)
                           (loghead logtail fq468-rotary-round-split-recombines-the-magnitude
                            fq468-rotary-low-bits-are-the-division-remainder))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-rotary-safety-shift-keeps-legal-inputs-in-the-narrow-output-range
  (implies (and (integerp acc) (<= -2147418112 acc) (<= acc 2147418112)
                (integerp exponent) (<= -32 exponent) (< exponent 31))
           (fq468-rotary-symmetric-mantissa-p (fq468-rotary-narrow (fq468-rotary-raw acc) exponent)))
  :hints (("Goal"
           :use ((:instance fq468-rotary-rounded-magnitude-respects-an-exact-integer-bound
                            (value acc) (cap 65534) (shift 15))
                 (:instance fq468-rotary-rounding-bits-implement-the-reference-shifts (value acc) (shift 15))
                 (:instance fq468-rotary-rounded-magnitude-respects-an-exact-integer-bound
                            (value (fq468-rotary-raw acc)) (cap 32767) (shift 1))
                 (:instance fq468-rotary-rounding-bits-implement-the-reference-shifts
                            (value (fq468-rotary-raw acc)) (shift 1)))
           :in-theory (e/d (fq468-rotary-symmetric-mantissa-p fq468-rotary-narrow fq468-rotary-raw abs)
                           (fq468-rotary-round-bits acl2::ssv-rne-shift))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-rotary-exponent31-has-an-exact-accumulator-threshold
  (implies (integerp acc)
           (equal (fq468-rotary-symmetric-mantissa-p (fq468-rotary-narrow (fq468-rotary-raw acc) 31))
                  (< (abs acc) 1073725440)))
  :hints (("Goal"
           :use ((:instance fq468-rotary-rounding-bits-implement-the-reference-shifts (value acc) (shift 15))
                 (:instance fq468-rotary-round-split-recombines-the-magnitude (x (abs acc)) (shift 15))
                 (:instance bitops::unsigned-byte-p-of-loghead (acl2::size1 15) (acl2::size 15)
                            (acl2::i (abs acc))))
           :cases ((equal (logtail 15 (abs acc)) 32767))
           :in-theory (e/d (fq468-rotary-symmetric-mantissa-p fq468-rotary-narrow fq468-rotary-raw
                            fq468-rotary-round-bits abs unsigned-byte-p acl2::integer-range-p)
                           (fq468-rotary-round-split-recombines-the-magnitude
                            fq468-rotary-low-bits-are-the-division-remainder
                            bitops::unsigned-byte-p-of-loghead loghead logtail acl2::ssv-rne-shift))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-rotary-exponent31-requires-the-actual-narrow-result-to-fit
  (let* ((a (fq468-rotary-accumulator0 32767 32767 32767 32767))
         (b (fq468-rotary-accumulator1 32767 32767 32767 32767)))
    (and (equal (fq468-rotary-narrow (fq468-rotary-raw a) 31) 0)
         (equal (fq468-rotary-narrow (fq468-rotary-raw b) 31) 65532)
         (equal (fq468-rotary-narrow (fq468-rotary-raw b) 30) 32766)))
  :hints (("Goal" :in-theory (enable fq468-rotary-narrow fq468-rotary-raw
                                     fq468-rotary-accumulator0 fq468-rotary-accumulator1)))
  :rule-classes nil)
