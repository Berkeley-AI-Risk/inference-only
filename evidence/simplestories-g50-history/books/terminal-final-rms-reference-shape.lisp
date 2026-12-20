(in-package "ACL2")

(include-book "final-rms-reference" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "rms-square-domain" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthm fq468-final-rms-unit-count
   (equal (len (ssv-unit-scale words root)) (len words))
   :hints (("Goal" :induct (ssv-unit-scale words root)
            :in-theory (e/d (ssv-unit-scale) (ssv-clip ssv-rne-div))))))

(local
 (defthm fq468-final-rms-product-count
   (equal (len (ssv-gamma-products units gamma row multiplier)) (len units))
   :hints (("Goal" :induct (ssv-gamma-products units gamma row multiplier)
            :in-theory (e/d (ssv-gamma-products) (ssv-bits ssv-signed))))))

(local
 (defthm fq468-final-rms-normalized-count
   (equal (len (ssv-mantissas values exps exponent)) (len values))
   :hints (("Goal" :induct (ssv-mantissas values exps exponent)
            :in-theory (e/d (ssv-mantissas) (ssv-clip ssv-rne-shift))))))

(defthm fq468-final-rms-reference-preserves-the-coordinate-count
  (and (equal (len (fq468-final-rms-raw-values frame image)) (len (cdr frame)))
       (equal (len (cdr (fq468-final-rms-reference frame image))) (len (cdr frame))))
  :hints (("Goal"
           :in-theory (e/d (fq468-final-rms-reference fq468-final-rms-raw-values
                            ssv-rms-unit ssv-normalize ssv-normalize-mixed)
                           (ssv-unit-scale ssv-gamma-products ssv-mantissas ssv-isqrt
                            ssv-rms-radicand ssv-repeat ssv-select-exponent
                            fq468-final-rms-gamma fq468-final-rms-metadata ssv-meta-multiplier)))))

(local
 (defthm fq468-final-rms-rounded-quotient-is-integer
   (integerp (ssv-rne-div value divisor))
   :hints (("Goal" :in-theory (enable ssv-rne-div)))))

(local
 (defthm fq468-final-rms-rounded-integer-shift-is-integer
   (implies (and (integerp value) (integerp amount))
            (integerp (ssv-rne-shift value amount)))
   :hints (("Goal" :in-theory (e/d (ssv-rne-shift) (ssv-rne-div))))))

(local
 (defthm fq468-final-rms-normalized-clocks-select-an-integer-exponent
   (integerp (ssv-exponent-down values exps exponent))
   :hints (("Goal" :induct (ssv-exponent-down values exps exponent)
            :in-theory (e/d (ssv-exponent-down) (ssv-fits))))))

(local
 (defthm fq468-final-rms-normalized-clip-is-a-legal-mantissa
   (implies (integerp value)
            (and (integerp (ssv-clip value)) (ssv-i16-p (ssv-clip value))))
   :hints (("Goal" :in-theory (enable ssv-clip ssv-i16-p)))))

(local
 (defthm fq468-final-rms-unit-values-are-integers
   (integer-listp (ssv-unit-scale words root))
   :hints (("Goal" :induct (ssv-unit-scale words root)
            :in-theory (e/d (ssv-unit-scale) (ssv-clip ssv-rne-div))))))

(local
 (defthm fq468-final-rms-product-values-are-integers
   (implies (and (integer-listp units) (integerp multiplier))
            (integer-listp (ssv-gamma-products units gamma row multiplier)))
   :hints (("Goal" :induct (ssv-gamma-products units gamma row multiplier)
            :in-theory (e/d (ssv-gamma-products ssv-signed ssv-bits) (floor mod))))))

(defthm fq468-final-rms-model-raw-inputs-are-integers
  (and (integer-listp (fq468-final-rms-raw-values frame image))
       (integerp (fq468-final-rms-source-exponent image)))
  :hints (("Goal"
           :in-theory (e/d (fq468-final-rms-raw-values fq468-final-rms-source-exponent
                            ssv-rms-unit ssv-meta-exponent ssv-meta-multiplier ssv-bits ssv-signed)
                           (fq468-final-rms-gamma fq468-final-rms-metadata ssv-isqrt
                            ssv-rms-radicand ssv-unit-scale ssv-gamma-products floor mod)))))

(local
 (defthm fq468-final-rms-normalization-exponent-is-integer
   (integerp (ssv-select-exponent values exps))
   :hints (("Goal" :in-theory (e/d (ssv-select-exponent) (ssv-exponent-down ssv-exponent-up
                                                       ssv-candidate))))))

(local
 (defthm fq468-final-rms-exponent-list-is-integer
   (implies (integerp exponent)
            (integer-listp (ssv-repeat n exponent)))
   :hints (("Goal" :induct (ssv-repeat n exponent) :in-theory (enable ssv-repeat)))))

(local
 (defthm fq468-final-rms-normalized-mantissas-fit-the-capture-domain
   (implies (and (integer-listp values) (integer-listp exps)
                 (equal (len values) (len exps)) (integerp exponent))
            (rp-capturable-mantissas (ssv-mantissas values exps exponent)))
   :hints (("Goal" :induct (ssv-mantissas values exps exponent)
            :in-theory (e/d (ssv-mantissas rp-capturable-mantissas)
                            (ssv-clip ssv-rne-shift ssv-i16-p))))))

(local
 (defthm fq468-final-rms-exponent-list-has-one-entry-per-coordinate
   (implies (natp n)
            (equal (len (ssv-repeat n exponent)) n))
   :hints (("Goal" :induct (ssv-repeat n exponent) :in-theory (enable ssv-repeat)))))

(defthm fq468-final-rms-model-normalized-words-fit-the-capture-domain
  (rp-capturable-mantissas (cdr (fq468-final-rms-reference frame image)))
  :hints (("Goal"
           :in-theory (e/d (fq468-final-rms-reference ssv-normalize ssv-normalize-mixed)
                           (fq468-final-rms-raw-values fq468-final-rms-source-exponent
                            ssv-exponent-down ssv-exponent-up ssv-candidate
                            ssv-select-exponent ssv-mantissas ssv-repeat
                            rp-capturable-mantissas)))))
