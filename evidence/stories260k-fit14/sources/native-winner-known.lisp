; Only the retained low nine physical lanes need to be binary.
(in-package "SV")
(include-book "native-winner-command" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(defthmd s14-mask-511-makes-the-retained-winner-an-unsigned-nine-bit-number
 (implies (4vec-boolmaskp word 511)
    (unsigned-byte-p 9 (4vec-concat 9 word 0)))
 :hints (("Goal" :in-theory (enable 4vec-boolmaskp 4vec-concat 4vec 4vec->lower 4vec->upper 2vec->val 2vec-p))
         (bitops::logbitp-reasoning)))
(local (defthmd s14-winner-binary-nine-has-the-physical-mask
 (implies (unsigned-byte-p 9 x) (4vec-boolmaskp x 511))
 :hints (("Goal" :in-theory (enable 4vec-boolmaskp 4vec->upper 4vec->lower unsigned-byte-p integer-range-p)))))
(defthmd s14-native-winner-control-mask-suffices-for-every-decoded-frame
 (let* ((p (s14-winner-native-command-fields prior rst rx))
        (d (s14-winner-sampled-bus *s14-winner-data-contact-names*
                      (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil))))
        (old (svex-env-lookup (s14-public-register-key "winner") prior))
        (next (svex-env-lookup (s14-public-register-key "winner") (s14-public-native-high prior rst rx))))
   (implies (and (bitp rst) (bitp rx) (s14-winner-public-domain p)
      (if (eql (s14-winner-public-gate p) 1) (unsigned-byte-p 9 d) (4vec-boolmaskp old 511)))
    (and (unsigned-byte-p 9 next) (4vec-boolmaskp next 511))))
 :hints (("Goal" :use (s14-fitted-winner-updates-from-actual-result-at-the-two-stores-and-frames-all-other-clocks
     (:instance s14-mask-511-makes-the-retained-winner-an-unsigned-nine-bit-number
           (word (svex-env-lookup (s14-public-register-key "winner") prior))))
   :in-theory (union-theories '(s14-winner-binary-nine-has-the-physical-mask) (theory 'minimal-theory))
   :do-not-induct t)))
(defthmd s14-real-winner-disabled-ce-preserves-the-control-mask-without-any-public-state-premise
 (let* ((old (svex-env-lookup (s14-public-register-key "winner") prior))
        (next (svex-env-lookup (s14-public-register-key "winner") (s14-public-native-high prior rst rx))))
  (implies (and (bitp rst) (bitp rx) (4vec-boolmaskp old 511)
     (equal (svex-env-lookup *s14-winner-clock-enable-name* (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil))) 0))
   (and (unsigned-byte-p 9 next) (4vec-boolmaskp next 511))))
 :hints (("Goal" :use (s14-winner-rising-edge-captures-nine-actual-result-pins-or-retains-the-prior
      (:instance s14-mask-511-makes-the-retained-winner-an-unsigned-nine-bit-number
        (word (svex-env-lookup (s14-public-register-key "winner") prior))))
   :in-theory (union-theories '(s14-winner-binary-nine-has-the-physical-mask (:e bitp) (:e equal)) (theory 'minimal-theory))
   :do-not-induct t)))
