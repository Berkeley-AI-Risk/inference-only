(in-package "ACL2")

(include-book "post-attention-rms-reference" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; The final shell service uses layer 5, kind 2. Its ROM selector is 12,
; and its coefficients and metadata have their own fixed image region.
(defund fq468-final-rms-rom-address (row)
  (+ 3072 row))

(defund fq468-final-rms-gamma (image)
  (ssv-region image 214250 10))

(defund fq468-final-rms-metadata (image)
  (ssv-region image 214260 1))

(defund fq468-final-rms-rom-word (image row)
  (fq468-post-rms-rom-word (fq468-final-rms-gamma image)
                         (fq468-final-rms-metadata image) 0 row))

(defund fq468-final-rms-source-exponent (image)
  (- (ssv-meta-exponent (fq468-final-rms-metadata image) 0) 27))

(defund fq468-final-rms-raw-values (hidden image)
  (ssv-gamma-products (ssv-rms-unit hidden) (fq468-final-rms-gamma image) 0
                      (ssv-meta-multiplier (fq468-final-rms-metadata image) 0)))

(defund fq468-final-rms-reference (hidden image)
  (ssv-normalize (fq468-final-rms-raw-values hidden image)
                 (fq468-final-rms-source-exponent image)))

(defthm fq468-final-rms-row-address-is-in-selector-12
  (implies (and (natp row) (< row 256))
           (and (unsigned-byte-p 12 (fq468-final-rms-rom-address row))
                (<= 3072 (fq468-final-rms-rom-address row))
                (< (fq468-final-rms-rom-address row) 3328)))
  :hints (("Goal" :in-theory (enable fq468-final-rms-rom-address
                                    unsigned-byte-p integer-range-p)))
  :rule-classes nil)

(defthm fq468-final-rms-rom-encoding-supplies-its-detached-weights
  (let* ((word (fq468-final-rms-rom-word image row))
         (meta (fq468-final-rms-metadata image))
         (coeff (ssv-bits (fq468-final-rms-gamma image) (* 10 row) 10))
         (mul (ssv-meta-multiplier meta 0))
         (exp (ssv-bits meta 0 8)))
    (implies (and (unsigned-byte-p 10 coeff) (unsigned-byte-p 16 mul) (unsigned-byte-p 8 exp))
             (and (equal (loghead 10 word) coeff)
                  (equal (loghead 16 (logtail 10 word)) mul)
                  (equal (loghead 8 (logtail 26 word)) exp))))
  :hints (("Goal" :use ((:instance fq468-post-rms-rom-encoding-supplies-the-model-parameters
                                  (gamma (fq468-final-rms-gamma image))
                                  (metadata (fq468-final-rms-metadata image)) (selector 0)))
           :in-theory (e/d (fq468-final-rms-rom-word)
                           (fq468-final-rms-gamma fq468-final-rms-metadata ssv-bits
                            ssv-meta-multiplier loghead logtail))
           :do-not-induct t))
  :rule-classes nil)
