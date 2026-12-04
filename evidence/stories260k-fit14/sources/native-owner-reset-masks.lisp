(in-package "SV")
(include-book "native-reset-known-control" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-reset-winner" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))

(defund s14-native-previous-controls-known (prior)
  (svex-env-check-boolmasks (cdr *s14-fitted-completion-inputs*) prior))

(assert-event
 (equal (cdr *s14-fitted-completion-inputs*)
        (append *s14-reset-known-control-bits*
                (list (cons (s14-public-register-key "winner") 511)))))

(local
 (defthm s14-checking-joined-control-masks
   (equal (svex-env-check-boolmasks (append a b) env)
          (and (svex-env-check-boolmasks a env)
               (svex-env-check-boolmasks b env)))
   :hints (("Goal" :induct (append a b)
     :in-theory (e/d (svex-env-check-boolmasks) (4vec-boolmaskp svex-env-lookup))))))

(local
 (defthmd s14-nine-bit-truncation-keeps-the-winner-mask
   (implies (and (4vec-p word) (4vec-boolmaskp word 511))
     (4vec-boolmaskp (4vec-concat 9 word 0) 511))
   :hints (("Goal" :in-theory (enable 4vec-boolmaskp 4vec-concat 4vec
                           4vec->lower 4vec->upper 2vec->val 2vec-p))
            (bitops::logbitp-reasoning))))

(local (defthm s14-native-winner-old-lookup-is-four-valued
  (4vec-p (svex-env-lookup key env))))

(defthmd s14-reset-establishes-all-owner-control-bits-with-a-known-old-winner
   (implies (and (bitp rx)
                 (4vec-boolmaskp (svex-env-lookup (s14-public-register-key "winner") prior) 511))
     (s14-native-previous-controls-known (s14-reset-state-actual prior rx)))
   :hints (("Goal"
      :use (s14-physical-reset-makes-the-public-control-fields-known
            s14-qualified-reset-retains-the-nine-physical-winner-bits
            (:instance s14-nine-bit-truncation-keeps-the-winner-mask
                (word (svex-env-lookup (s14-public-register-key "winner") prior)))
            (:instance s14-checking-joined-control-masks
                   (a *s14-reset-known-control-bits*)
                   (b (list (cons (s14-public-register-key "winner") 511)))
                   (env (s14-reset-state-actual prior rx))))
      :in-theory (union-theories '(s14-native-previous-controls-known
          (:e binary-append)
          svex-env-check-boolmasks s14-native-winner-old-lookup-is-four-valued
          (:e svex-env-check-boolmasks) (:e s14-public-register-key)
          (:e svar-p) (:e endp) (:e car) (:e cdr) car-cons cdr-cons)
        (theory 'minimal-theory))
      :do-not-induct t)))

(local
 (defthmd s14-known-cold-register-lookup-is-an-integer
   (implies (and (svar-p key) (member-equal key keys))
        (integerp (svex-env-lookup key (s14-native-cold-keys keys powerup))))
   :hints (("Goal" :induct (s14-native-cold-keys keys powerup)
      :in-theory (enable s14-native-cold-keys svex-env-lookup 4vec-fix 4vec-p)))))

(local
 (defthmd s14-integer-word-has-known-mask-bits
   (implies (integerp word) (4vec-boolmaskp word mask))
   :hints (("Goal" :in-theory (enable 4vec-boolmaskp 4vec->lower 4vec->upper 4vec-p)))))

(defthmd s14-first-qualified-reset-types-all-public-owner-control-bits
   (implies (bitp rx)
     (s14-native-previous-controls-known
       (s14-reset-state-actual (s14-native-cold powerup) rx)))
   :hints (("Goal"
      :use ((:instance s14-reset-establishes-all-owner-control-bits-with-a-known-old-winner
                       (prior (s14-native-cold powerup)))
            (:instance s14-integer-word-has-known-mask-bits
                (word (svex-env-lookup (s14-public-register-key "winner") (s14-native-cold powerup)))
                (mask 511))
            (:instance s14-known-cold-register-lookup-is-an-integer
                (key (s14-public-register-key "winner"))
                (keys (svex-alist-keys (car (s14-machine-tables))))))
      :in-theory (union-theories '(s14-native-cold
                  (:e s14-public-register-key) (:e svar-p) (:e member-equal)
                  (:e s14-machine-tables) (:e car) (:e svex-alist-keys))
                  (theory 'minimal-theory))
      :do-not-induct t)))
