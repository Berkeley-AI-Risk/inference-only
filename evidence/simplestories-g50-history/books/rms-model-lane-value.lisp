(in-package "SV")
(include-book "rms-model-lane-domain" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "rms-gamma-image" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(defun qum-root (frame) (acl2::ssv-isqrt (acl2::ssv-rms-radicand frame)))
(defun qum-products (frame) (acl2::ssv-gamma-products (acl2::ssv-rms-unit frame) *fq468-model-layer-zero-gamma* 0 18950))
(defun qum-unit (frame x)
 (loghead 16 (max -32767 (min 32767 (logext 64 (loghead 64 (acl2::ssv-rne-div (ash x 12) (qum-root frame))))))))
(defun qum-value (frame x lane)
 (loghead 50 (* (logext 16 (qum-unit frame x)) (logext 10 (acl2::ssv-bits *fq468-model-layer-zero-gamma* (* 10 lane) 10)) 18950)))
(local (defthm qum-floor-one (implies (integerp x) (equal (floor x 1) x))
 :hints (("Goal" :in-theory (enable floor truncate nonnegative-integer-quotient)))))
(defthm qum-shift-twelve
 (implies (integerp x) (equal (ash x 12) (* 4096 x)))
 :hints (("Goal" :in-theory (enable ash))))
(local (defthm qum-unit-list-constructors
 (implies (consp xs)
  (and (consp (acl2::ssv-unit-scale xs root))
       (equal (car (acl2::ssv-unit-scale xs root)) (acl2::ssv-clip (acl2::ssv-rne-div (* (car xs) 4096) root)))
       (equal (cdr (acl2::ssv-unit-scale xs root)) (acl2::ssv-unit-scale (cdr xs) root))))
 :hints (("Goal" :expand ((acl2::ssv-unit-scale xs root))
  :in-theory (disable acl2::ssv-unit-scale acl2::ssv-clip acl2::ssv-rne-div)))))
(local (defthm qum-gamma-list-constructors
 (implies (consp xs)
  (and (consp (acl2::ssv-gamma-products xs gamma base multiplier))
       (equal (car (acl2::ssv-gamma-products xs gamma base multiplier)) (* (car xs) (acl2::ssv-signed (acl2::ssv-bits gamma (* 10 base) 10) 10) multiplier))
       (equal (cdr (acl2::ssv-gamma-products xs gamma base multiplier)) (acl2::ssv-gamma-products (cdr xs) gamma (+ 1 base) multiplier))))
 :hints (("Goal" :expand ((acl2::ssv-gamma-products xs gamma base multiplier))
  :in-theory (disable acl2::ssv-gamma-products acl2::ssv-bits acl2::ssv-signed)))))
(defun qum-list-ind (xs base i)
 (if (or (endp xs) (zp i)) (list xs base i) (qum-list-ind (cdr xs) (+ 1 (ifix base)) (1- i))))
(defthm qum-length-of-units (equal (len (acl2::ssv-unit-scale xs root)) (len xs))
 :hints (("Goal" :induct (acl2::ssv-unit-scale xs root)
  :in-theory (e/d (acl2::ssv-unit-scale) (acl2::ssv-clip acl2::ssv-rne-div)))))
(defthm qum-length-of-products (equal (len (acl2::ssv-gamma-products xs gamma base multiplier)) (len xs))
 :hints (("Goal" :induct (acl2::ssv-gamma-products xs gamma base multiplier)
  :in-theory (e/d (acl2::ssv-gamma-products) (acl2::ssv-signed acl2::ssv-bits)))))
(defthm qum-ith-unit
 (implies (and (natp i) (< i (len xs)))
  (equal (nth i (acl2::ssv-unit-scale xs root)) (acl2::ssv-clip (acl2::ssv-rne-div (* (nth i xs) 4096) root))))
 :hints (("Goal" :induct (qum-list-ind xs 0 i)
  :in-theory (e/d (acl2::ssv-unit-scale nth) (acl2::ssv-rne-div acl2::ssv-clip)))))
(defthm qum-ith-gamma-product
 (implies (and (natp i) (integerp base) (< i (len xs)))
  (equal (nth i (acl2::ssv-gamma-products xs gamma base multiplier))
   (* (nth i xs) (acl2::ssv-signed (acl2::ssv-bits gamma (* 10 (+ base i)) 10) 10) multiplier)))
 :hints (("Goal" :induct (qum-list-ind xs base i)
  :in-theory (e/d (acl2::ssv-gamma-products nth) (acl2::ssv-signed acl2::ssv-bits)))))
(defthm qum-model-frame-product-count
 (equal (len (qum-products frame)) (len (cdr frame)))
 :hints (("Goal" :in-theory (e/d (qum-products acl2::ssv-rms-unit)
                              (acl2::ssv-unit-scale acl2::ssv-gamma-products)))))
(defun qum-gamma-identity (lane)
 (let ((coefficient (acl2::ssv-bits *fq468-model-layer-zero-gamma* (* 10 lane) 10)))
   (and (not (equal coefficient 512))
        (equal (acl2::ssv-signed coefficient 10)
               (logext 10 (acl2::ssv-bits *fq468-model-layer-zero-gamma* (* 10 lane) 10))))))
(defun qum-gamma-check (n)
 (if (zp n) t (and (qum-gamma-identity (1- n)) (qum-gamma-check (1- n)))))
; Only the 256 immutable gamma fields are evaluated. Tokens are symbolic.
(assert-event (qum-gamma-check 256))
(local (defthm qum-gamma-checked-index
 (implies (and (natp lane) (natp n) (< lane n) (qum-gamma-check n)) (qum-gamma-identity lane))
 :hints (("Goal" :induct (qum-gamma-check n) :in-theory (e/d (qum-gamma-check) (qum-gamma-identity)))) :rule-classes nil))
(local (defthm qum-signed-coefficient-is-bitops-logext
 (implies (unsigned-byte-p 8 lane)
  (equal (acl2::ssv-signed (acl2::ssv-bits *fq468-model-layer-zero-gamma* (* 10 lane) 10) 10)
         (logext 10 (acl2::ssv-bits *fq468-model-layer-zero-gamma* (* 10 lane) 10))))
 :hints (("Goal" :use ((:instance qum-gamma-checked-index (n 256)))
  :in-theory (e/d (qum-gamma-identity unsigned-byte-p integer-range-p) (acl2::ssv-signed acl2::ssv-bits logext logtail)) :do-not-induct t))))
(defthm qum-product-roundtrip
 (implies (and (signed-byte-p 16 unit) (signed-byte-p 10 gamma))
  (equal (logext 50 (* unit gamma 18950)) (* unit gamma 18950)))
 :hints (("Goal" :use (qud-gain-product-domain)
  :in-theory (disable signed-byte-p logext))))
(defthm qum-model-gamma-fits-the-guarded-divider
 (implies (unsigned-byte-p 8 lane)
          (not (equal (acl2::ssv-bits *fq468-model-layer-zero-gamma* (* 10 lane) 10)
                      512)))
 :hints (("Goal" :use ((:instance qum-gamma-checked-index (n 256)))
          :in-theory (e/d (qum-gamma-identity unsigned-byte-p integer-range-p)
                          (acl2::ssv-bits acl2::ssv-signed logext logtail))
          :do-not-induct t))
 :rule-classes nil)

(local (defthm qum-coordinate-numerator-has-the-divider-width
 (implies (signed-byte-p 16 (nth lane (cdr frame)))
          (and (integerp (nth lane (cdr frame)))
               (unsigned-byte-p 28
                 (abs (* 4096 (nth lane (cdr frame)))))))
 :hints (("Goal" :use ((:instance qud-numerator-domain (x (nth lane (cdr frame)))))
          :in-theory (enable signed-byte-p integer-range-p)))
 :rule-classes nil))

(defthm qum-hardware-record-decodes-to-the-indexed-model-product
 (let ((x (nth lane (cdr frame))))
   (implies (and (unsigned-byte-p 8 lane) (< lane (len (cdr frame)))
                 (signed-byte-p 16 x) (posp (qum-root frame)))
            (equal (logext 50 (qum-value frame x lane)) (nth lane (qum-products frame)))))
 :hints (("Goal"
  :use (qum-coordinate-numerator-has-the-divider-width
        (:instance qud-generic-rounded-division-fits-the-actual-response-word
          (numer (* 4096 (nth lane (cdr frame)))) (denom (qum-root frame)))
        (:instance qum-product-roundtrip
          (unit (acl2::ssv-clip
                  (acl2::ssv-rne-div (* 4096 (nth lane (cdr frame))) (qum-root frame))))
          (gamma (logext 10 (acl2::ssv-bits *fq468-model-layer-zero-gamma* (* 10 lane) 10)))))
  :in-theory (e/d (qum-value qum-unit qum-root qum-products acl2::ssv-rms-unit
                   unsigned-byte-p integer-range-p acl2::ssv-clip)
                  (acl2::ssv-unit-scale acl2::ssv-gamma-products acl2::ssv-rne-div
                   acl2::ssv-isqrt acl2::ssv-rms-radicand acl2::ssv-signed
                   acl2::ssv-bits loghead logext logtail nth))
  :do-not-induct t))
 :rule-classes nil)
