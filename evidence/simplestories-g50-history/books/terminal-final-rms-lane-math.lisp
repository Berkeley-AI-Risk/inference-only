(in-package "SV")

(include-book "rms-model-lane-value" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "final-rms-reference" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "g50-checked-solver" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defund fq468-final-rms-unit-word (word root)
  (let ((rounded (logext 64 (loghead 64 (acl2::ssv-rne-div (ash (logext 16 word) 12) root)))))
    (loghead 16 (max -32767 (min 32767 rounded)))))

(local
 (defthm fq468-final-rms-unit-word-decodes-to-the-clipped-quotient
   (let* ((x (logext 16 word))
          (quotient (acl2::ssv-rne-div (* 4096 x) root)))
     (implies (and (unsigned-byte-p 16 word) (posp root))
              (and (unsigned-byte-p 16 (fq468-final-rms-unit-word word root))
                   (equal (logext 16 (fq468-final-rms-unit-word word root)) (acl2::ssv-clip quotient)))))
   :hints (("Goal"
            :use ((:instance qud-numerator-domain (x (logext 16 word)))
                  (:instance qud-generic-rounded-division-fits-the-actual-response-word
                             (numer (* 4096 (logext 16 word))) (denom root))
                  (:instance qum-shift-twelve (x (logext 16 word)))
                  (:instance qud-clip-domain (q (acl2::ssv-rne-div (* 4096 (logext 16 word)) root))))
            :in-theory (e/d (fq468-final-rms-unit-word acl2::ssv-clip)
                            (acl2::ssv-rne-div loghead logext ash signed-byte-p unsigned-byte-p))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-multiplied-raw-value-fits-signed-fifty
   (implies (and (signed-byte-p 16 unit) (signed-byte-p 10 gamma))
            (signed-byte-p 50 (* unit gamma 23930)))
   :hints (("Goal" :in-theory (enable signed-byte-p integer-range-p) :nonlinearp t))))

(local
 (defthm fq468-final-rms-encoded-product-decodes-without-wrap
   (let ((product (* (logext 16 unit) (logext 10 coefficient) 23930)))
     (equal (logext 50 (loghead 50 product)) product))
   :hints (("Goal"
            :use ((:instance fq468-final-rms-multiplied-raw-value-fits-signed-fifty
                             (unit (logext 16 unit)) (gamma (logext 10 coefficient)))
                  (:instance acl2::logext-identity (acl2::size 50)
                             (acl2::i (* (logext 16 unit) (logext 10 coefficient) 23930))))
            :in-theory (disable loghead logext signed-byte-p acl2::logext-identity)
            :do-not-induct t))))

(local
 (fgl::def-fgl-thm fq468-final-rms-ten-bit-value-decodes-as-signed
   (implies (unsigned-byte-p 10 coefficient)
            (equal (acl2::ssv-signed coefficient 10) (logext 10 coefficient)))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-model-coefficient-matches-the-signed-dsp-port
   (let ((coefficient (acl2::ssv-bits gamma offset 10)))
     (equal (acl2::ssv-signed coefficient 10) (logext 10 coefficient)))
   :hints (("Goal"
            :use ((:instance fq468-final-rms-ten-bit-value-decodes-as-signed
                             (coefficient (acl2::ssv-bits gamma offset 10))))
            :in-theory (e/d (acl2::ssv-bits bitops::unsigned-byte-p-of-logand-2)
                            (acl2::ssv-signed logext ash logand))))))

(defthm fq468-final-rms-decoded-lane-product-is-the-detached-model-value
  (let* ((x (nth lane (cdr frame)))
         (word (loghead 16 x))
         (root (acl2::ssv-isqrt (acl2::ssv-rms-radicand frame)))
         (coefficient (acl2::ssv-bits (acl2::fq468-final-rms-gamma image) (* 10 lane) 10))
         (raw (* (logext 16 (fq468-final-rms-unit-word word root)) (logext 10 coefficient) 23930)))
    (implies (and (natp lane) (< lane (len (cdr frame)))
                  (signed-byte-p 16 x) (posp root)
                  (equal (acl2::ssv-meta-multiplier (acl2::fq468-final-rms-metadata image) 0) 23930))
             (equal (logext 50 (loghead 50 raw))
                    (nth lane (acl2::fq468-final-rms-raw-values frame image)))))
  :hints (("Goal"
           :use ((:instance fq468-final-rms-unit-word-decodes-to-the-clipped-quotient
                            (word (loghead 16 (nth lane (cdr frame))))
                            (root (acl2::ssv-isqrt (acl2::ssv-rms-radicand frame))))
                 (:instance bitops::cancel-loghead-under-logext
                            (bitops::m 16) (bitops::n 16) (bitops::x (nth lane (cdr frame))))
                 (:instance acl2::logext-identity (acl2::size 16) (acl2::i (nth lane (cdr frame))))
                 (:instance fq468-final-rms-encoded-product-decodes-without-wrap
                            (unit (fq468-final-rms-unit-word (loghead 16 (nth lane (cdr frame)))
                                                            (acl2::ssv-isqrt (acl2::ssv-rms-radicand frame))))
                            (coefficient (acl2::ssv-bits (acl2::fq468-final-rms-gamma image) (* 10 lane) 10))))
           :in-theory (e/d (acl2::fq468-final-rms-raw-values acl2::ssv-rms-unit)
                           (fq468-final-rms-unit-word acl2::fq468-final-rms-gamma acl2::fq468-final-rms-metadata
                            acl2::ssv-meta-multiplier acl2::ssv-bits acl2::ssv-signed
                            acl2::ssv-rms-radicand acl2::ssv-isqrt acl2::ssv-rne-div acl2::ssv-clip
                            acl2::ssv-unit-scale acl2::ssv-gamma-products
                            bitops::cancel-loghead-under-logext acl2::logext-identity loghead logext nth))
           :do-not-induct t))
  :rule-classes nil)
