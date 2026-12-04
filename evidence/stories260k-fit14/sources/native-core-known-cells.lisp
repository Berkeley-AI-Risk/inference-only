(in-package "SV")
(include-book "native-public-known-cells" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(local
 (defthmd s14-known-truncation-supplies-the-original-register-mask
  (implies (and (natp width) (integerp (4vec-concat width value 0)))
     (4vec-boolmaskp value (logmask width)))
  :hints (("Goal" :in-theory
   (e/d (4vec-concat 4vec-boolmaskp 4vec 4vec->lower 4vec->upper
         bitops::logand-with-bitmask bitops::bitmaskp-of-logmask bitops::integer-length-of-logmask
         bitops::loghead-of-logxor bitops::logxor-of-self)
        (logmask))))))

(local
 (defthmd s14-known-truncated-physical-word-evaluates-as-its-low-slice
   (implies (member-equal width '(1 2 3 4 7 8 9 10))
     (equal (svex-eval (s14-public-limit-term width word) env)
            (4vec-concat width (svex-eval word env) 0)))
   :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply)
            :do-not-induct t))))

(make-event (value (s14-certify-next-public-mask '("core" . "last_q") 7 's14-native-next-last-position-bits-are-known)))
(make-event (value (s14-certify-next-public-mask '("core" . "ell") 3 's14-native-next-layer-bits-are-known)))
(make-event (value (s14-certify-next-public-mask "tape_addr" 7 's14-native-next-position-bits-are-known)))
