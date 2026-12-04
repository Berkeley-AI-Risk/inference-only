(in-package "SV")
(include-book "native-scratch-store-mux-value" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s14-mask-agreement-is-low-word-agreement
  (implies (natp width)
    (equal (equal (logand (logmask width) (logxor x y)) 0)
           (equal (loghead width x) (loghead width y))))
  :hints (("Goal" :in-theory (e/d (bitops::logand-with-bitmask bitops::loghead-of-logxor
      bitops::bitmaskp-of-logmask bitops::integer-length-of-logmask bitops::logxor-equal-0)
      (logmask loghead logxor))))))

(defthmd s14-fitted-masked-word-is-binary-iff-the-low-width-is-binary
  (implies (natp width)
    (equal (4vec-boolmaskp val (logmask width))
           (integerp (4vec-concat width val 0))))
  :hints (("Goal" :in-theory (e/d (4vec-boolmaskp 4vec-concat 4vec 4vec->upper 4vec->lower
      s14-mask-agreement-is-low-word-agreement) (logmask loghead logxor)))))
