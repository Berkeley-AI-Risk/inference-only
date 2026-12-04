(in-package "SV")
(include-book "native-exp-legal-response-state" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-reset-state" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(local
 (defthmd s14-exp-reset-status-at-the-two-actual-registers
   (implies (member-equal field '("exp_valid" "exp_range"))
    (equal (svex-eval (m5d-vg-status-bit field) prior)
           (s14-native-state-slice (cons "core" field) 1 0 prior)))
   :hints (("Goal" :in-theory
        (enable m5d-vg-status-bit s14-public-previous-term s14-public-limit-term
          s14-native-state-slice svex-eval svexlist-eval svex-apply s14-public-register-key
          4vec-part-select 4vec-concat 4vec-zero-ext 4vec-rsh 4vec-shift-core 2vec-p 2vec->val 2vec)
    :do-not-induct t))))

(local
 (defthmd s14-known-reset-minimum-clears-the-two-exponential-flags
   (implies (and (bitp rx) (member-equal field '("exp_valid" "exp_range")))
    (equal (s14-native-state-slice (cons "core" field) 1 0 (s14-reset-state-minimum rx)) 0))
   :hints (("Goal" :cases ((equal field "exp_valid") (equal field "exp_range"))
      :in-theory (union-theories '(bitp member-equal (:e s14-native-state-slice)
                   (:e s14-reset-state-minimum) (:e cons))
                   (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-exp-response-is-safe-on-the-actual-asserted-reset-from-any-prior
 (implies (bitp rx)
   (s14-exp-physical-response-range-safe (s14-public-native-high prior 0 rx)))
 :hints (("Goal"
    :use ((:instance s14-qualified-reset-state-is-above-computed-minimum (old prior))
          (:instance s14-known-reset-minimum-clears-the-two-exponential-flags (field "exp_valid"))
          (:instance s14-known-reset-minimum-clears-the-two-exponential-flags (field "exp_range"))
          (:instance s14-known-native-state-slices-survive-refinement
                (lower (s14-reset-state-minimum rx)) (actual (s14-reset-state-actual prior rx))
                (path '("core" . "exp_valid")) (width 1) (offset 0))
          (:instance s14-known-native-state-slices-survive-refinement
                (lower (s14-reset-state-minimum rx)) (actual (s14-reset-state-actual prior rx))
                (path '("core" . "exp_range")) (width 1) (offset 0)))
    :in-theory (union-theories '(s14-reset-state-actual s14-public-native-high
                  s14-exp-physical-response-range-safe s14-exp-reset-status-at-the-two-actual-registers
                  (:e member-equal) (:e integerp))
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
