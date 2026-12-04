(in-package "SV")
(include-book "root-math" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "model-ranges" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defthm s14-positive-radicand-has-positive-23-bit-m1-root
 (implies (and (posp rad) (unsigned-byte-p 45 rad))
   (let ((v (acl2::s14-m1-op :isqrt rad 0 0)))
     (and (posp v) (unsigned-byte-p 23 v) (signed-byte-p 48 v)
          (<= (* v v) rad) (< rad (* (+ 1 v) (+ 1 v))))))
 :hints (("Goal"
   :use ((:instance acl2::ssv-isqrt-is-the-floor-square-root (acl2::n rad))
         (:instance s14-pilot-root-scan-is-the-reference-scan (n rad) (bits (integer-length rad)) (acc 0)))
   :in-theory (e/d (acl2::s14-m1-op acl2::tp-value acl2::ssv-isqrt
                    posp unsigned-byte-p signed-byte-p integer-range-p)
                 (acl2::tp-root-iter acl2::ssv-isqrt-bits integer-length))
   :nonlinearp t :do-not-induct t))
 :rule-classes nil)
(defthm s14-rms-normalization-uses-a-positive-physical-divisor
 (implies (and (acl2::s14-a16-listp xs) (<= (len xs) 64))
  (let* ((ss (acl2::s14-rms-scan xs 0)) (rad (acl2::s14-m1-op :mac 10737 ss 256))
         (den (acl2::s14-m1-op :isqrt rad 0 0)))
    (and (unsigned-byte-p 45 rad) (posp den) (unsigned-byte-p 23 den) (signed-byte-p 48 den))))
 :hints (("Goal" :use ((:instance acl2::s14-m1-rms-64-products-and-radicand-fit (acl2::xs xs))
     (:instance s14-positive-radicand-has-positive-23-bit-m1-root
         (rad (acl2::s14-m1-op :mac 10737 (acl2::s14-rms-scan xs 0) 256))))
    :in-theory (theory 'minimal-theory)
    :do-not-induct t))
 :rule-classes nil)
