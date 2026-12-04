(in-package "SV")
(include-book "routed-product-vendor" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))
(local (fgl::def-fgl-thm s14-low-26-extend-to-positive27
 (implies (integerp x) (equal (logext 27 (loghead 26 x)) (loghead 26 x)))))
(local (fgl::def-fgl-thm s14-high-21-to-signed-27
 (implies (integerp x) (equal (logext 27 (loghead 27 (logext 21 (logtail 26 x)))) (logext 21 (logtail 26 x))))))
(local (fgl::def-fgl-thm s14-dsp-b-extends-33-to-36
 (implies (integerp x) (equal (logext 36 (loghead 36 (logext 33 x))) (logext 33 x)))))
(local (fgl::def-fgl-thm s14-trained-27-holds-w10
 (implies (integerp x) (equal (logext 27 (loghead 27 (logext 10 x))) (logext 10 x)))))
(local (fgl::def-fgl-thm s14-trained-18-holds-a16
 (implies (integerp x) (equal (logext 18 (loghead 18 (logext 16 x))) (logext 16 x)))))
(local (fgl::def-fgl-thm s14-native-low-26-after-45-and-48
 (implies (integerp x) (equal (logext 26 (loghead 48 (logext 45 x))) (logext 26 x)))))
(local (defthm s14-upper-dsp-shift-has-the-same-low-word
 (equal (loghead 64 (ash (loghead 63 y) 26)) (loghead 64 (ash y 26)))
 :hints (("Goal" :in-theory (enable bitops::loghead-of-ash)))))
(local (defthm s14-native-truncated-upper-uses-only-38-bits
 (implies (and (integerp x) (integerp y))
   (equal (loghead 64 (+ x (ash (loghead 63 y) 26))) (loghead 64 (+ x (ash y 26)))))
 :hints (("Goal" :use ((:instance bitops::loghead-of-+-of-loghead-same (acl2::n 64) (acl2::x x) (acl2::y (ash (loghead 63 y) 26)))
                       (:instance bitops::loghead-of-+-of-loghead-same (acl2::n 64) (acl2::x x) (acl2::y (ash y 26))))
    :in-theory (disable bitops::loghead-of-+-of-loghead-same loghead ash) :do-not-induct t))))
(local (defthm s14-low-26-by-signed33-fits-within-signed63
 (implies (and (unsigned-byte-p 26 x) (signed-byte-p 33 y))
   (signed-byte-p 63 (* x y)))
 :hints (("Goal" :in-theory (enable unsigned-byte-p signed-byte-p integer-range-p) :nonlinearp t))))
(local (defthm s14-sign63-of-low-dsp-product
 (implies (and (unsigned-byte-p 26 x) (signed-byte-p 33 y))
   (equal (logext 63 (loghead 63 (* x y))) (* x y)))
 :hints (("Goal" :use (s14-low-26-by-signed33-fits-within-signed63
          (:instance acl2::logext-identity (acl2::size 63) (acl2::i (* x y)))) :in-theory (disable logext loghead signed-byte-p)))))
(local (fgl::def-fgl-thm s14-signed47-from-routed-26-and-21-input-pieces
 (implies (integerp x)
   (equal (+ (loghead 26 x) (ash (logext 21 (logtail 26 x)) 26)) (logext 47 x)))))
(local (defthmd s14-distribute-and-reassemble-dsp-products
 (implies (and (integerp a) (integerp b))
  (equal (+ (* (loghead 26 a) b) (ash (* (logext 21 (logtail 26 a)) b) 26)) (* (logext 47 a) b)))
 :hints (("Goal" :use (s14-signed47-from-routed-26-and-21-input-pieces
            (:instance s14-signed47-from-routed-26-and-21-input-pieces (x a)))
     :in-theory (e/d (bitops::ash-is-expt-*-x) (loghead logtail logext)) :do-not-induct t))))
(defun s14-routed-low-dout (a b)
 (s14-dsp-dout nil (loghead 26 a) (loghead 36 (logext 33 b))))
(defun s14-routed-high-dout (a b)
 (s14-dsp-dout nil (loghead 27 (logext 21 (logtail 26 a))) (loghead 36 (logext 33 b))))
(defun s14-routed-trained-dout (w x)
 (s14-dsp-dout t (loghead 27 (logext 10 w)) (loghead 18 (logext 16 x))))
(defthmd s14-lower-general-dsp-does-the-unsigned-low-limb-times-signed-b
 (implies (and (integerp a) (integerp b))
   (equal (logext 63 (s14-routed-low-dout a b)) (* (loghead 26 a) (logext 33 b))))
 :hints (("Goal" :use ((:instance s14-literal-general-dsp-produces-the-signed27-by-signed36-product (a (loghead 26 a)) (b (loghead 36 (logext 33 b))))
        (:instance s14-sign63-of-low-dsp-product (x (loghead 26 a)) (y (logext 33 b))))
    :in-theory (e/d (s14-routed-low-dout) (s14-dsp-dout loghead logtail logext unsigned-byte-p signed-byte-p)) :do-not-induct t)))
(defthmd s14-upper-general-dsp-does-the-signed-high-limb-times-signed-b
 (implies (and (integerp a) (integerp b))
   (equal (s14-routed-high-dout a b) (loghead 63 (* (logext 21 (logtail 26 a)) (logext 33 b)))))
 :hints (("Goal" :use ((:instance s14-literal-general-dsp-produces-the-signed27-by-signed36-product
       (a (loghead 27 (logext 21 (logtail 26 a)))) (b (loghead 36 (logext 33 b)))))
    :in-theory (e/d (s14-routed-high-dout) (s14-dsp-dout loghead logtail logext)) :do-not-induct t)))
(local (defthm s14-w10-a16-multiplication-is-signed26
 (implies (and (signed-byte-p 10 a) (signed-byte-p 16 b)) (signed-byte-p 26 (* a b)))
 :hints (("Goal" :in-theory (enable signed-byte-p integer-range-p) :nonlinearp t))))
(defthmd s14-trained-dsp-signed-26-bits-are-the-exact-trained-product
 (implies (and (integerp w) (integerp x))
   (equal (logext 26 (s14-routed-trained-dout w x)) (* (logext 10 w) (logext 16 x))))
 :hints (("Goal" :use ((:instance s14-literal-w10-dsp-produces-the-signed27-by-signed18-product
          (a (loghead 27 (logext 10 w))) (b (loghead 18 (logext 16 x))))
       (:instance s14-w10-a16-multiplication-is-signed26 (a (logext 10 w)) (b (logext 16 x)))
       (:instance acl2::logext-identity (acl2::size 26) (acl2::i (* (logext 10 w) (logext 16 x)))))
   :in-theory (e/d (s14-routed-trained-dout) (s14-dsp-dout loghead logtail logext signed-byte-p)) :do-not-induct t)))
(defthm s14-literal-general-dsp-pair-and-shift-produce-the-signed47-by-signed33-low-word
 (implies (and (integerp a) (integerp b))
  (equal (loghead 64 (+ (logext 63 (s14-routed-low-dout a b)) (ash (s14-routed-high-dout a b) 26)))
         (loghead 64 (* (logext 47 a) (logext 33 b)))))
 :hints (("Goal" :use (s14-lower-general-dsp-does-the-unsigned-low-limb-times-signed-b s14-upper-general-dsp-does-the-signed-high-limb-times-signed-b
       (:instance s14-native-truncated-upper-uses-only-38-bits (x (* (loghead 26 a) (logext 33 b))) (y (* (logext 21 (logtail 26 a)) (logext 33 b))))
       (:instance s14-distribute-and-reassemble-dsp-products (b (logext 33 b))))
   :in-theory (disable s14-routed-low-dout s14-routed-high-dout loghead logext logtail ash) :do-not-induct t)) :rule-classes nil)
