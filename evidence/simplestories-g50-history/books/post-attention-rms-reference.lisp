(in-package "ACL2")

(include-book "ssv-spec" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "ihs/basic-definitions" :dir :system :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-post-rms-selector (layer)
  (+ (* 2 layer) 1))

(defund fq468-post-rms-rom-address (layer row)
  (+ (* 256 (fq468-post-rms-selector layer)) row))

(defthm fq468-post-rms-address-stays-in-the-layer-post-attention-bank
  (implies (and (natp layer) (< layer 6) (natp row) (< row 256))
           (and (unsigned-byte-p 4 (fq468-post-rms-selector layer))
                (unsigned-byte-p 12 (fq468-post-rms-rom-address layer row))
                (<= 256 (fq468-post-rms-rom-address layer row))
                (< (fq468-post-rms-rom-address layer row) 3072)))
  :hints (("Goal" :in-theory (enable fq468-post-rms-selector fq468-post-rms-rom-address
                                    unsigned-byte-p integer-range-p)))
  :rule-classes nil)

(defund fq468-post-rms-gamma-image (layer image)
  (ssv-region image (+ 211800 (* 10 (fq468-post-rms-selector layer))) 10))

(defund fq468-rms-metadata-image (image)
  (ssv-region image 214248 2))

(defund fq468-post-rms-rom-word (selector-gamma metadata selector row)
  (logapp 10 (ssv-bits selector-gamma (* 10 row) 10)
          (logapp 16 (ssv-meta-multiplier metadata selector)
                  (ssv-bits metadata (* 32 selector) 8))))

(defund fq468-post-rms-raw-values (layer hidden image)
  (ssv-gamma-products
   (ssv-rms-unit hidden) (fq468-post-rms-gamma-image layer image) 0
   (ssv-meta-multiplier (fq468-rms-metadata-image image) (fq468-post-rms-selector layer))))

(defund fq468-post-rms-source-exponent (layer image)
  (- (ssv-meta-exponent (fq468-rms-metadata-image image) (fq468-post-rms-selector layer)) 27))

(defund fq468-post-rms-reference (layer hidden image)
  (ssv-normalize (fq468-post-rms-raw-values layer hidden image)
                 (fq468-post-rms-source-exponent layer image)))

; An initialized word of the immutable ROM provides the signed coefficient,
; unsigned multiplier, and raw-product exponent used by the RMS lane.
(defthm fq468-post-rms-rom-encoding-supplies-the-model-parameters
  (let* ((word (fq468-post-rms-rom-word gamma metadata selector row))
         (coeff (ssv-bits gamma (* 10 row) 10))
         (multiplier (ssv-meta-multiplier metadata selector))
         (exponent (ssv-bits metadata (* 32 selector) 8)))
    (implies (and (unsigned-byte-p 10 coeff)
                  (unsigned-byte-p 16 multiplier)
                  (unsigned-byte-p 8 exponent))
             (and (equal (loghead 10 word) coeff)
                  (equal (loghead 16 (logtail 10 word)) multiplier)
                  (equal (loghead 8 (logtail 26 word)) exponent))))
  :hints (("Goal"
           :in-theory (e/d (fq468-post-rms-rom-word loghead-identity)
                           (ssv-bits ssv-meta-multiplier loghead logtail logapp))
           :do-not-induct t))
  :rule-classes nil)
