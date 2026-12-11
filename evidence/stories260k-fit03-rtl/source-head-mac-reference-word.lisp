(in-package "SV")
(include-book "source-head-mac-window"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-a-signed-ten-by-sixteen-product-fits-the-lane-width
  (implies (and (unsigned-byte-p 10 coefficient) (unsigned-byte-p 16 activation))
    (signed-byte-p 26 (* (logext 10 coefficient) (logext 16 activation))))
  :rule-classes nil))

(defthm stories260k-fit03-the-retired-tied-logit-word-is-the-low-forty-bits-of-the-reference-multiply-add
  (implies (and (unsigned-byte-p 40 dot) (unsigned-byte-p 10 coefficient) (unsigned-byte-p 16 activation))
    (equal (loghead 40 (s03-tied-logit-mac-word dot coefficient activation))
           (loghead 40 (+ (logext 40 dot) (* (logext 10 coefficient) (logext 16 activation))))))
  :hints (("Goal"
           :use (s03-a-signed-ten-by-sixteen-product-fits-the-lane-width)
           :in-theory (enable s03-tied-logit-mac-word)))
  :rule-classes nil)

(defthm stories260k-fit03-the-physical-tied-logit-word-decodes-to-the-exact-reference-accumulation-when-in-range
  (let ((exact (+ (logext 40 dot) (* (logext 10 coefficient) (logext 16 activation)))))
    (implies (and (unsigned-byte-p 40 dot) (unsigned-byte-p 10 coefficient) (unsigned-byte-p 16 activation)
                  (signed-byte-p 40 exact))
      (equal (logext 40 (loghead 40 (s03-tied-logit-mac-word dot coefficient activation))) exact)))
  :hints (("Goal"
           :use (stories260k-fit03-the-retired-tied-logit-word-is-the-low-forty-bits-of-the-reference-multiply-add
                 (:instance bitops::cancel-loghead-under-logext
                            (m 40) (n 40)
                            (x (+ (logext 40 dot) (* (logext 10 coefficient) (logext 16 activation))))))
           :in-theory (e/d (acl2::logext-identity)
                           (s03-tied-logit-mac-word bitops::cancel-loghead-under-logext signed-byte-p))))
  :rule-classes nil)
