(in-package "SV")

(include-book "attention-softmax-sum" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "arithmetic-3/floor-mod/floor-mod" :dir :system))
(local (include-book "kestrel/arithmetic-light/floor" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-attention-probability (term denominator)
  (round (* 32767 term) denominator))

; The selected divider uses its exact quotient and remainder. On a tie
; it increments exactly when the retained quotient is odd.
(defund fq468-attention-round-quotient (quotient remainder denominator)
  (+ quotient (if (or (< denominator (* 2 remainder))
                      (and (equal (* 2 remainder) denominator) (oddp quotient)))
                  1 0)))

(local (defthm fq468-attention-round-fraction-is-the-floor-residual
  (implies (rationalp x)
           (equal (mod x 1) (- x (floor x 1))))
  :hints (("Goal" :in-theory (e/d (mod) (floor))))
  :rule-classes nil))

(local (defthm fq468-attention-rational-round-is-within-half
  (implies (rationalp x)
           (and (<= (- x 1/2) (round x 1))
                (<= (round x 1) (+ x 1/2))))
  :hints (("Goal"
           :use ((:instance acl2::round-to-floor (acl2::x x) (acl2::y 1))
                 fq468-attention-round-fraction-is-the-floor-residual)
           :in-theory (disable round floor mod acl2::round-to-floor)
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-attention-divide-rounds-the-rational-quotient
  (implies (and (rationalp n) (posp d))
           (equal (round n d) (round (/ n d) 1)))
  :hints (("Goal" :in-theory (enable round)))
  :rule-classes nil))

(local (defthm fq468-attention-rational-quotient-and-remainder
  (implies (and (natp quotient) (natp remainder) (posp denominator) (< remainder denominator))
           (let* ((fraction (/ remainder denominator))
                  (x (/ (+ (* quotient denominator) remainder) denominator)))
             (and (equal x (+ quotient fraction))
                  (equal (floor x 1) quotient)
                  (equal (mod x 1) fraction))))
  :hints (("Goal"
           :use ((:instance acl2::floor-unique
                            (acl2::i (+ quotient (/ remainder denominator))) (acl2::j 1) (acl2::n quotient)))
           :in-theory (e/d (mod) (floor))))
  :rule-classes nil))

(defthm fq468-attention-quotient-and-remainder-produce-nearest-even
  (implies (and (natp quotient) (natp remainder) (posp denominator)
                (< remainder denominator) (equal numerator (+ (* quotient denominator) remainder)))
           (equal (fq468-attention-round-quotient quotient remainder denominator)
                  (round numerator denominator)))
  :hints (("Goal"
           :use (fq468-attention-rational-quotient-and-remainder
                 (:instance fq468-attention-divide-rounds-the-rational-quotient (n numerator) (d denominator))
                 (:instance acl2::round-to-floor (acl2::x (/ numerator denominator)) (acl2::y 1)))
           :in-theory (e/d (fq468-attention-round-quotient)
                           (round floor mod acl2::round-to-floor))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-attention-positive-scaling-preserves-an-upper-bound
  (implies (and (rationalp a) (rationalp b) (rationalp c) (<= a b) (<= 0 c))
           (<= (* c a) (* c b)))
  :hints (("Goal" :nonlinearp t :do-not-induct t))
  :rule-classes nil))

(defthm fq468-attention-probability-rounding-is-nonnegative-and-bounded
  (implies (and (natp term) (posp denominator) (<= term denominator))
           (and (natp (fq468-attention-probability term denominator))
                (<= (fq468-attention-probability term denominator) 32767)))
  :hints (("Goal"
           :use ((:instance fq468-attention-rational-round-is-within-half
                            (x (/ (* 32767 term) denominator)))
                 (:instance fq468-attention-divide-rounds-the-rational-quotient
                            (n (* 32767 term)) (d denominator))
                 (:instance fq468-attention-positive-scaling-preserves-an-upper-bound
                            (a term) (b denominator) (c (* 32767 (/ denominator)))))
           :in-theory (e/d (fq468-attention-probability)
                           (round acl2::round-to-floor acl2::<-*-/-right-commuted))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-attention-probability-round-increases-by-at-most-half
  (implies (and (natp term) (posp denominator))
           (<= (fq468-attention-probability term denominator)
               (+ (/ (* 32767 term) denominator) 1/2)))
  :hints (("Goal"
           :use ((:instance fq468-attention-rational-round-is-within-half
                            (x (/ (* 32767 term) denominator)))
                 (:instance fq468-attention-divide-rounds-the-rational-quotient
                            (n (* 32767 term)) (d denominator)))
           :in-theory (e/d (fq468-attention-probability) (round acl2::round-to-floor))))
  :rule-classes nil)

; A real completed probability operation retains an owned accepted
; numerator and divisor. The service witness identifies the terminal
; radix quotient, remainder, and exact physical packed write.
(defund fq468-attention-probability-return-clock (attention divider workspace head index numerator denominator k outs)
  (let* ((quotient (fq468-attention-pin 'quotient divider k outs))
         (remainder (fq468-attention-pin 'remainder divider k outs)))
    (and (equal (fq468-attention-pin 'phase attention k outs) 11)
         (equal (fq468-attention-pin 'interface-live attention k outs) 1)
         (equal (fq468-attention-pin 'head attention k outs) head)
         (equal (fq468-attention-pin 'element attention k outs) index)
         (equal (fq468-attention-pin 'result-valid divider k outs) 1)
         (equal (fq468-attention-pin 'result-ready divider k outs) 1)
         (equal (fq468-attention-pin 'result-fault divider k outs) 0)
         (natp quotient) (natp remainder) (< remainder denominator)
         (equal numerator (+ (* quotient denominator) remainder))
         (equal (fq468-attention-pin 'result divider k outs)
                (fq468-attention-round-quotient quotient remainder denominator))
         (equal (fq468-attention-pin 'write workspace k outs) 1)
         (equal (fq468-attention-pin 'write-address workspace k outs) (logapp 11 index head))
         (equal (fq468-attention-pin 'bank0-write workspace k outs)
                (loghead 16 (fq468-attention-pin 'result divider k outs))))))

(local (defthm fq468-attention-probability-selects-a-positive-exponential
  (implies (and (natp index) (< index (len terms)) (fq468-attention-exp-terms-legal terms))
           (posp (nth index terms)))
  :hints (("Goal" :induct (nth index terms)))
  :rule-classes nil))

(defthm fq468-attention-probability-store-is-the-indexed-nearest-even-ratio
  (let* ((term (nth index terms))
         (denominator (fq468-attention-exp-sum (len terms) terms))
         (probability (fq468-attention-probability term denominator)))
    (implies (and (unsigned-byte-p 2 head) (natp index) (< index (len terms)) (<= (len terms) 2048)
                  (fq468-attention-exp-terms-legal terms)
                  (fq468-attention-probability-return-clock attention divider workspace head index
                                                            (* 32767 term) denominator k outs))
             (and (equal (fq468-attention-pin 'write-address workspace k outs) (logapp 11 index head))
                  (equal (fq468-attention-pin 'bank0-write workspace k outs) probability)
                  (natp probability) (<= probability 32767))))
  :hints (("Goal"
           :use (fq468-attention-probability-operand-bounds
                 (:instance fq468-attention-probability-selects-a-positive-exponential
                      (index (fq468-attention-pin 'element attention k outs)))
                 (:instance fq468-attention-quotient-and-remainder-produce-nearest-even
                     (numerator (* 32767 (nth index terms))) (denominator (fq468-attention-exp-sum (len terms) terms))
                     (quotient (fq468-attention-pin 'quotient divider k outs))
                     (remainder (fq468-attention-pin 'remainder divider k outs)))
                 (:instance fq468-attention-probability-rounding-is-nonnegative-and-bounded
                     (term (nth index terms)) (denominator (fq468-attention-exp-sum (len terms) terms))))
           :in-theory (e/d (fq468-attention-probability-return-clock fq468-attention-probability
                            acl2::loghead-identity unsigned-byte-p acl2::integer-range-p)
                           (fq468-attention-exp-sum fq468-attention-exp-terms-legal
                            fq468-attention-round-quotient logapp loghead nth floor mod round acl2::round-to-floor))
           :do-not-induct t))
  :rule-classes nil)
