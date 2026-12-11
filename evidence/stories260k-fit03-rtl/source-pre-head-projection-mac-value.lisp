(in-package "SV")
(include-book "source-pre-head-projection-product-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-a-projection-lane-product-of-its-encoded-operands-fits-twenty-six-signed-bits
  (implies (and (unsigned-byte-p 10 weight) (unsigned-byte-p 16 activation))
    (signed-byte-p 26 (* (logext 10 weight) (logext 16 activation))))
  :rule-classes nil))

(local (defthmd s03-the-projection-lane-signed-inputs-recover-the-exact-product
  (implies (and (signed-byte-p 10 weight) (signed-byte-p 16 activation))
    (equal (logext 26 (loghead 26 (* (logext 10 (loghead 10 weight))
                                     (logext 16 (loghead 16 activation)))))
           (* weight activation)))
  :hints (("Goal"
           :use ((:instance s03-a-projection-lane-product-of-its-encoded-operands-fits-twenty-six-signed-bits
                            (weight (loghead 10 weight)) (activation (loghead 16 activation))))
           :in-theory (enable bitops::unsigned-byte-p-of-loghead bitops::cancel-loghead-under-logext
                              acl2::logext-identity)
           :do-not-induct t))))

(defthmd s03-the-fitted-trained-projection-mac-word-is-the-reference-accumulator-plus-the-exact-product
  (implies (and (integerp accumulator) (signed-byte-p 10 weight) (signed-byte-p 16 activation))
    (equal (loghead 64
             (+ (loghead 64 accumulator)
                (loghead 64
                  (logext 26 (loghead 26
                    (* (logext 10 (loghead 10 weight)) (logext 16 (loghead 16 activation))))))))
           (loghead 64 (+ accumulator (* weight activation)))))
  :hints (("Goal"
           :use (s03-the-projection-lane-signed-inputs-recover-the-exact-product
                 (:instance bitops::loghead-of-+-of-loghead-same
                            (n 64) (x accumulator) (y (* weight activation)))
                 (:instance bitops::loghead-of-+-of-loghead-same
                            (n 64) (x (* weight activation)) (y (loghead 64 accumulator))))
           :in-theory (enable acl2::commutativity-of-+)
           :do-not '(preprocess)
           :do-not-induct t)))
