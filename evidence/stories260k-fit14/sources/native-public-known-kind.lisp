(in-package "SV")
(include-book "native-public-known-cells" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local
 (defthmd s14-kind-mask-is-contained-in-the-low-byte
   (equal (logand 203 (loghead 8 x)) (logand 203 x))
   :hints (("Goal" :use ((:instance bitops::associativity-of-logand (a 203) (b 255) (c x))
                       (:instance bitops::logand-with-bitmask (mask 255) (i x)))
      :in-theory (union-theories '((:e bitops::bitmaskp)
              (:e logand) (:e loghead) (:e integer-length))
            (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-four-vector-low-byte-is-its-two-integer-slices
   (equal (4vec-concat 8 x 0)
          (4vec (loghead 8 (4vec->upper x)) (loghead 8 (4vec->lower x))))
   :hints (("Goal" :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 4vec
                            2vec-p 2vec->val)
            :do-not-induct t))))

(local
 (defthmd s14-known-kind-mask-is-invariant-through-the-low-byte
   (equal (4vec-boolmaskp (4vec-concat 8 x 0) 203) (4vec-boolmaskp x 203))
   :hints (("Goal" :use (s14-four-vector-low-byte-is-its-two-integer-slices
                         (:instance bitops::loghead-of-logxor (a 8)
                          (x (4vec->lower x)) (y (4vec->upper x))))
      :in-theory (e/d (4vec-boolmaskp s14-kind-mask-is-contained-in-the-low-byte)
                  (4vec-concat bitops::loghead-of-logxor))
      :do-not-induct t))))

(local
 (fgl::def-fgl-thm s14-numeric-selected-byte-implies-known-kind-bits
    (implies (and (unsigned-byte-p 8 upper) (unsigned-byte-p 8 lower)
                  (integerp (4vec-bitand (4vec upper lower) 203)))
      (4vec-boolmaskp (4vec upper lower) 203))
    :rule-classes nil))

(local
 (defthmd s14-selected-low-byte-kind-known-in-the-original-register
   (implies (integerp (4vec-bitand (4vec-concat 8 x 0) 203))
     (4vec-boolmaskp x 203))
   :hints (("Goal" :use (s14-four-vector-low-byte-is-its-two-integer-slices
                         s14-known-kind-mask-is-invariant-through-the-low-byte
                         (:instance s14-numeric-selected-byte-implies-known-kind-bits
                          (upper (loghead 8 (4vec->upper x)))
                          (lower (loghead 8 (4vec->lower x)))))
      :in-theory (union-theories '(bitops::unsigned-byte-p-of-loghead (:e nfix) (:e <))
                                (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t))))

(defund s14-physical-kind-mask-form (word)
  (svex-call 'bitand (list (s14-public-limit-term 8 word) 203)))

(local
 (defthmd s14-eval-physical-kind-mask-form
   (equal (svex-eval (s14-physical-kind-mask-form word) env)
          (4vec-bitand (4vec-concat 8 (svex-eval word env) 0) 203))
   :hints (("Goal" :in-theory (enable s14-physical-kind-mask-form
                    s14-public-limit-term svex-eval svexlist-eval svex-apply)
            :do-not-induct t))))

(make-event
 (b* ((word (s14-physical-kind-mask-form (s14-public-register-form "response_kind")))
      (check (s14-public-unsigned-check 8 word))
      (proof (s14-public-proof-for-difference (s14-public-bit-difference check -1)
                           *s14-native-public-known-input-masks*)))
   (value `(defthmd s14-native-response-kind-used-bits-stay-known
      (implies (and (bitp rst) (bitp rx)
               (svex-env-boolmasks-ok (s14-public-native-base rst rx prior)
                                     *s14-native-public-known-input-masks*))
        (4vec-boolmaskp
           (svex-env-lookup (s14-public-register-key "response_kind")
                            (s14-public-native-high prior rst rx)) 203))
      :hints (("Goal" :use
        ((:instance s14-public-verified-outputs-agree
                (lhs ',check) (rhs -1) (masks *s14-native-public-known-input-masks*)
                (proof ',proof) (env (s14-public-native-base rst rx prior)))
         (:instance s14-public-symbolic-unsigned-check-is-the-integer-type
             (w 8) (term ',word) (env (s14-public-native-base rst rx prior)))
         (:instance s14-eval-physical-kind-mask-form (word (s14-public-register-form "response_kind"))
             (env (s14-public-native-base rst rx prior)))
         (:instance s14-public-fitted-register-on-the-real-rising-edge (name "response_kind"))
         (:instance s14-selected-low-byte-kind-known-in-the-original-register
             (x (svex-env-lookup (s14-public-register-key "response_kind")
                                      (s14-public-native-high prior rst rx)))))
        :in-theory (union-theories '(unsigned-byte-p integer-range-p (:e member-equal)
                (:e s14-physical-kind-mask-form) (:e s14-public-register-form)
                (:e s14-public-unsigned-check) svex-eval-of-quoted (:e svar-boolmasks-p)
                (:e s14-snapshot-verified-proof) (:e s14-public-bit-difference)
                (:e svex-kind) (:e svex-quote->val))
             (theory 'minimal-theory))
        :do-not '(preprocess) :do-not-induct t))))))
