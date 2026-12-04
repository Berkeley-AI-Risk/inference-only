(in-package "SV")
(include-book "native-public-mode-clock" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-reset-state" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))

(defconst *s14-reset-known-control-bits*
  (remove-assoc-equal (s14-public-register-key "winner")
                     (cdr *s14-fitted-completion-inputs*)))

(local
 (defthmd s14-known-boolean-bits-stay-known-in-a-refinement
   (implies (and (4vec-<<= lower actual) (4vec-boolmaskp lower mask))
     (4vec-boolmaskp actual mask))
   :hints (("Goal" :in-theory (enable 4vec-<<= 4vec-boolmaskp))
           (bitops::logbitp-reasoning))))

(defthmd s14-known-control-word-masks-survive-environment-refinement
  (implies (and (svex-env-<<= lower actual) (svex-env-check-boolmasks masks lower))
    (svex-env-check-boolmasks masks actual))
  :hints (("Goal" :induct (svex-env-check-boolmasks masks lower)
           :in-theory (e/d (svex-env-check-boolmasks)
                           (4vec-<<= 4vec-boolmaskp svex-env-<<= svex-env-lookup)))
          ("Subgoal *1/2"
           :use ((:instance svex-env-<<=-necc (x lower) (y actual) (var (caar masks)))
                 (:instance s14-known-boolean-bits-stay-known-in-a-refinement
                   (lower (svex-env-lookup (caar masks) lower))
                   (actual (svex-env-lookup (caar masks) actual))
                   (mask (cdar masks)))))))

(local
 (defthmd s14-minimal-native-reset-fixes-the-control-bits
   (implies (bitp rx)
     (svex-env-check-boolmasks *s14-reset-known-control-bits* (s14-reset-state-minimum rx)))
   :hints (("Goal" :in-theory (union-theories '(bitp (:e svex-env-check-boolmasks)
                                 (:e s14-reset-state-minimum)) (theory 'minimal-theory))
            :do-not-induct t))))

(defthmd s14-physical-reset-makes-the-public-control-fields-known
  (implies (bitp rx)
    (svex-env-check-boolmasks *s14-reset-known-control-bits*
                             (s14-reset-state-actual prior rx)))
  :hints (("Goal" :use
          ((:instance s14-qualified-reset-state-is-above-computed-minimum (old prior))
           s14-minimal-native-reset-fixes-the-control-bits
           (:instance s14-known-control-word-masks-survive-environment-refinement
              (lower (s14-reset-state-minimum rx)) (actual (s14-reset-state-actual prior rx))
              (masks *s14-reset-known-control-bits*)))
           :in-theory (theory 'minimal-theory) :do-not-induct t)))
