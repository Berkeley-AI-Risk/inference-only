; Connect the captured token to the ten fitted embedding address contacts.
(in-package "SV")

(include-book "native-scalar-m1-frame" :dir :fit14-widths :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-original-address-cones" :dir :fit14-rom :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defconst *s14-embedding-token-delay-key* (s14-public-register-key '("core" . "token_operand")))
(defconst *s14-embedding-token-delay-mask* (list (cons *s14-embedding-token-delay-key* 1023)))

(defund s14-embedding-token-low-term ()
  (s14-public-limit-term 10 (svex-var *s14-embedding-token-delay-key*)))

(local
 (make-event
   (b* ((lhs (s14-fetch-original-physical-token-term))
        (rhs (s14-embedding-token-low-term))
        (proof (s14-public-proof-for-difference
                 (s14-public-bit-difference lhs rhs) *s14-embedding-token-delay-mask*)))
     (value
      `(defthmd s14-the-embedding-token-cone-reads-the-ten-fitted-latch-bits
         (implies (svex-env-boolmasks-ok env *s14-embedding-token-delay-mask*)
           (equal (svex-eval (s14-fetch-original-physical-token-term) env)
                  (svex-eval (s14-embedding-token-low-term) env)))
         :hints (("Goal"
           :use ((:instance s14-public-verified-outputs-agree
                   (lhs (s14-fetch-original-physical-token-term))
                   (rhs (s14-embedding-token-low-term))
                   (masks *s14-embedding-token-delay-mask*) (proof ',proof)))
           :in-theory (union-theories '((:e s14-fetch-original-physical-token-term)
                  (:e s14-embedding-token-low-term) (:e s14-public-bit-difference)
                  (:e svar-boolmasks-p) (:e s14-snapshot-verified-proof))
                (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))))))

(local
 (defthmd s14-embedding-token-pin-binding-lookup
   (equal (svex-env-lookup key (cons (cons pin value) rest))
          (if (equal (svar-fix key) pin) (4vec-fix value) (svex-env-lookup key rest)))
   :hints (("Goal" :in-theory (enable svex-env-lookup)))))

(local
 (defthmd s14-the-embedding-token-latch-is-unshadowed-by-sampled-pins
   (equal (svex-env-lookup *s14-embedding-token-delay-key* (s14-public-native-base 1 rx prior))
          (svex-env-lookup *s14-embedding-token-delay-key* prior))
   :hints (("Goal"
     :in-theory (union-theories '(s14-public-native-base s14-public-base-env
                   s14-embedding-token-pin-binding-lookup svex-env-lookup-of-append
                   (:e svar-fix) (:e equal) (:e s14-machine-tables) (:e car) (:e cdr)
                   (:e svex-env-boundp) (:e svar-p))
                 (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-known-embedding-token-truncation-satisfies-the-low-mask
   (implies (and (natp width) (integerp (4vec-concat width token 0)))
     (4vec-boolmaskp token (logmask width)))
   :hints (("Goal"
     :in-theory (e/d (4vec-concat 4vec-boolmaskp 4vec 4vec->lower 4vec->upper
                  bitops::logand-with-bitmask bitops::bitmaskp-of-logmask
                  bitops::integer-length-of-logmask bitops::loghead-of-logxor bitops::logxor-of-self)
                 (logmask))
     :do-not-induct t))))

(local
 (defthmd s14-token-limit-term-reads-the-fitted-delay-key
   (equal (svex-eval (s14-embedding-token-low-term) env)
          (4vec-concat 10 (svex-env-lookup *s14-embedding-token-delay-key* env) 0))
   :hints (("Goal"
     :in-theory (e/d (s14-embedding-token-low-term s14-public-limit-term
                      svex-eval svexlist-eval svex-apply)
                     (4vec-concat svex-env-lookup))
     :do-not-induct t))))

(local
 (defthmd s14-known-token-latch-qualifies-the-compiled-embedding-token-cone
   (implies (integerp (s14-scalar-actual-word :token t prior))
     (equal (svex-eval (s14-fetch-original-physical-token-term)
                        (s14-public-native-base 1 rx prior))
            (s14-scalar-actual-word :token t prior)))
   :hints (("Goal"
     :use ((:instance s14-the-embedding-token-cone-reads-the-ten-fitted-latch-bits
              (env (s14-public-native-base 1 rx prior)))
           (:instance svex-env-check-boolmasks-correct
              (env (s14-public-native-base 1 rx prior))
              (boolmasks *s14-embedding-token-delay-mask*))
           (:instance s14-known-embedding-token-truncation-satisfies-the-low-mask
              (width 10) (token (svex-env-lookup *s14-embedding-token-delay-key* prior))))
     :in-theory (union-theories '(s14-token-limit-term-reads-the-fitted-delay-key
           s14-the-embedding-token-latch-is-unshadowed-by-sampled-pins
           s14-scalar-actual-word s14-scalar-native-part svex-env-check-boolmasks
           (:e s14-scalar-native-lane) (:e s14-public-register-key) (:e assoc-equal)
           (:e svar-p) (:e svar-boolmasks-p) (:e svex-var) (:e logmask) (:e natp) (:e len) (:e nth) (:e car) (:e cdr) (:e endp)
           (:e equal) car-cons cdr-cons)
         (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-a-fitted-token-fetch-supplies-the-exact-original-embedding-token-on-the-next-sample
  (let* ((next (s14-public-native-high prior 1 rx))
         (word (acl2::tp-read '(:token) ram rom tape)))
    (implies (and (bitp rx)
                  (equal (car (s14-scalar-clock-word :token prior 1 rx)) 1)
                  (s14-native-defined-scalar-agrees :token marks prior ram rom tape)
                  (acl2::s14-word-defined '(:token) marks)
                  (unsigned-byte-p 9 word))
      (equal (svex-eval (s14-fetch-original-physical-token-term)
                        (s14-public-native-base 1 next-rx next))
             word)))
  :hints (("Goal"
    :use ((:instance s14-an-enabled-defined-native-scalar-fetch-copies-the-original-model-cell
             (bank :token) (rst 1))
          (:instance s14-known-token-latch-qualifies-the-compiled-embedding-token-cone
             (prior (s14-public-native-high prior 1 rx)) (rx next-rx)))
    :in-theory (union-theories '(acl2::loghead-identity unsigned-byte-p integer-range-p
                  (:e s14-scalar-m1-width) (:e assoc-equal) (:e bitp) (:e equal) (:e <) (:e expt)
                  (:t acl2::loghead-type))
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
