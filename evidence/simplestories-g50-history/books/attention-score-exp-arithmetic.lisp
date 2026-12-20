(in-package "SV")

(include-book "embedding-normalizer-shift-scalar" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-attention-score-exp-delta (score maximum)
  (- (logext 16 score) (logext 16 maximum)))

(defund fq468-attention-score-exp-shift (exponent)
  (- (+ (logext 8 exponent) 8)))

(defund fq468-attention-score-exp-rounded (score maximum exponent)
  (acl2::ssv-rne-shift (fq468-attention-score-exp-delta score maximum)
                      (fq468-attention-score-exp-shift exponent)))

(defund fq468-attention-score-exp-index (score maximum exponent)
  (min 4096 (- (fq468-attention-score-exp-rounded score maximum exponent))))

(local (defthm fq468-attention-exp-left-shift-fits-the-signed-shifter
  (implies (and (signed-byte-p 17 delta) (natp amount) (<= amount 39))
           (signed-byte-p 64 (ash delta amount)))
  :hints (("Goal"
           :use ((:instance bitops::signed-byte-p-incr
                   (acl2::a 17) (acl2::b (- 64 amount)) (acl2::x delta)))
           :in-theory (e/d (bitops::signed-byte-p-of-ash-split)
                           (ash signed-byte-p bitops::signed-byte-p-incr))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-attention-exp-rounding-a-nonpositive-difference-stays-nonpositive
  (implies (and (integerp delta) (<= delta 0) (integerp shift))
           (and (integerp (acl2::ssv-rne-shift delta shift))
                (<= (acl2::ssv-rne-shift delta shift) 0)))
  :hints (("Goal"
           :use ((:instance fq468-rne-right-matches-model-rounding (value delta) (amount shift)))
           :cases ((< shift 0) (equal shift 0) (> shift 62))
           :in-theory
           (e/d (acl2::ssv-rne-shift fq468-rne-right)
                ((tau-system) acl2::ssv-rne-div acl2::expt-minus logtail loghead logbitp))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-attention-exp-operands-fit-the-shifter-and-encode-without-wrap
  (let ((delta (fq468-attention-score-exp-delta score maximum))
        (shift (fq468-attention-score-exp-shift exponent)))
    (implies (and (<= -32 (logext 8 exponent)) (<= (logext 8 exponent) 31)
                  (<= (logext 16 score) (logext 16 maximum)))
             (and (signed-byte-p 17 delta) (<= delta 0)
                  (signed-byte-p 37 delta) (signed-byte-p 50 delta)
                  (signed-byte-p 9 shift) (<= -39 shift) (<= shift 24)
                  (unsigned-byte-p 64 (loghead 64 delta)) (unsigned-byte-p 9 (loghead 9 shift))
                  (equal (logext 64 (loghead 64 delta)) delta)
                  (equal (logext 9 (loghead 9 shift)) shift))))
  :hints (("Goal"
           :in-theory
           (e/d (fq468-attention-score-exp-delta fq468-attention-score-exp-shift
                 bitops::cancel-loghead-under-logext acl2::logext-identity
                 bitops::unsigned-byte-p-of-loghead signed-byte-p acl2::integer-range-p)
                ((tau-system) loghead logext))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-attention-exp-rounding-is-fault-free-with-a-bounded-lut-index
  (let* ((delta (fq468-attention-score-exp-delta score maximum))
         (shift (fq468-attention-score-exp-shift exponent))
         (word (fq468-shift-word delta shift))
         (rounded (fq468-attention-score-exp-rounded score maximum exponent))
         (index (fq468-attention-score-exp-index score maximum exponent)))
    (implies (and (<= -32 (logext 8 exponent)) (<= (logext 8 exponent) 31)
                  (<= (logext 16 score) (logext 16 maximum)))
             (and (not (fq468-shift-fault delta shift))
                  (unsigned-byte-p 64 word) (equal (logext 64 word) rounded)
                  (integerp rounded) (<= rounded 0)
                  (unsigned-byte-p 13 index) (<= index 4096))))
  :hints (("Goal"
           :use (fq468-attention-exp-operands-fit-the-shifter-and-encode-without-wrap
                 (:instance fq468-attention-exp-left-shift-fits-the-signed-shifter
                   (delta (fq468-attention-score-exp-delta score maximum))
                   (amount (- (fq468-attention-score-exp-shift exponent))))
                 (:instance fq468-attention-exp-rounding-a-nonpositive-difference-stays-nonpositive
                   (delta (fq468-attention-score-exp-delta score maximum))
                   (shift (fq468-attention-score-exp-shift exponent)))
                 (:instance fq468-embedding-fault-free-signed-shift-word-equals-scalar-rounding
                   (value (fq468-attention-score-exp-delta score maximum))
                   (shift (fq468-attention-score-exp-shift exponent))))
           :in-theory
           (e/d (fq468-attention-score-exp-rounded fq468-attention-score-exp-index
                 fq468-shift-fault fq468-shift-word bitops::unsigned-byte-p-of-loghead
                 unsigned-byte-p acl2::integer-range-p)
                ((tau-system) signed-byte-p fq468-attention-score-exp-delta fq468-attention-score-exp-shift
                 acl2::ssv-rne-shift fq468-rne-right ash loghead logext))
           :do-not '(generalize eliminate-destructors)
           :do-not-induct t))
  :rule-classes nil)
