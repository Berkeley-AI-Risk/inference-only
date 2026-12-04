(in-package "SV")
(include-book "native-effect-retire-values" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (defthmd s14-retire-one-board-base
 (equal (s14-snapshot-state-env prior rst rx) (s14-public-native-base rst rx prior))
 :hints (("Goal" :in-theory (union-theories '(s14-snapshot-state-env s14-public-native-base s14-public-base-env)
    (theory 'minimal-theory))))))
(local (defthmd s14-retire-one-preedge
 (equal (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)) (s14-public-native-pre prior rst rx))
 :hints (("Goal" :in-theory (union-theories '(s14-public-native-pre s14-native-observed-rise
         s14-half-clock-has-pair-shape mv-nth (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons)
         (theory 'minimal-theory)) :do-not-induct t))))
(defthmd s14-retire-every-storage-bank-selects-the-two-transfers
 (implies (and (s14-effect-native-retire-p prior rst rx) (s14-fitted-owner-inputs-known prior rst rx))
    (equal (s14-sampled-storage-strobes acl2::*s14-native-event-lanes* (s14-public-native-pre prior rst rx)) *s14-effect-retire-mask*))
 :hints (("Goal" :use (s14-the-original-94-strobe-observer-is-a-function-of-only-low-clock-board-state s14-retire-one-preedge
          (:instance s14-effect-terminal-strobe-mask-selects-only-best-and-tape-writes (env (s14-public-native-base rst rx prior))))
    :in-theory (union-theories '(s14-effect-retiring-storage-mask s14-effect-retire-term-follows-the-fitted-done-edge
        s14-retire-one-board-base s14-fitted-owner-inputs-known (:e s14-native-strobe-catalog) (:e s14-snapshot-classify-strobes))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd s14-retire-actual-sampled-reset-permit-and-done-bits
 (let ((pre (s14-public-native-pre prior rst rx)))
  (implies (and (s14-effect-native-retire-p prior rst rx) (s14-fitted-owner-inputs-known prior rst rx))
    (and (equal (s14-control-sample :rst pre) 1) (equal (s14-control-sample :permit pre) 1)
         (equal (s14-control-sample :done pre) 1))))
 :hints (("Goal" :use ((:instance s14-retire-native-reset-is-released (env (s14-public-native-base rst rx prior)))
         (:instance s14-retire-native-clear-allows-commit (env (s14-public-native-base rst rx prior)))
         (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation (wire "chip/service/service_rst_n"))
         (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation (wire "chip/service/n216_7"))
         s14-effect-actual-before-after-environments
         (:instance s14-effect-observed-control-is-the-fitted-wire-when-known
                  (wire "chip/service/service_rst_n") (name :rst) (snapshot (s14-public-native-pre prior rst rx)))
         (:instance s14-effect-observed-control-is-the-fitted-wire-when-known
                  (wire "chip/service/n216_7") (name :permit) (snapshot (s14-public-native-pre prior rst rx)))
         (:instance s14-effect-observed-control-is-the-fitted-wire-when-known
                  (wire "chip/service/done_Z") (name :done) (snapshot (s14-public-native-pre prior rst rx))))
    :in-theory (union-theories '(s14-retire-values-pair s14-effect-retire-term-follows-the-fitted-done-edge
       s14-fitted-owner-inputs-known s14-effect-native-retire-p svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)
       (:e s14-machine-tables) (:e svex-lookup) (:e assoc-equal) (:e bitp) (:e stringp) (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd s14-retire-real-winner-and-length-are-natural
 (let ((env (s14-fitted-metadata-env (s14-public-native-base rst rx prior))))
  (implies (and (bitp rst) (s14-native-legal-control-statep prior))
     (and (natp (svex-env-lookup "winner" env)) (natp (svex-env-lookup "length" env)))))
 :hints (("Goal" :use (s14-uart-legal-native-state-types-the-request-and-the-command-cut)
    :in-theory (union-theories '(s14-reply-classification-inputs-p unsigned-byte-p integer-range-p natp)
     (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd s14-retire-winner-terms-are-real-native-metadata
 (let* ((base (s14-public-native-base rst rx prior)) (env (s14-fitted-metadata-env base))
        (winner (svex-env-lookup "winner" env)))
  (implies (and (s14-effect-native-retire-p prior rst rx) (s14-fitted-owner-inputs-known prior rst rx))
    (and (equal (svex-eval (s14-effect-word-expression (s14-effect-winner-wires)) base) winner)
         (equal (svex-eval (s14-effect-word-expression (s14-effect-tape-bits t)) base) winner)
         (equal (svex-eval (s14-effect-word-expression (s14-effect-tape-bits nil)) base) (svex-env-lookup "length" env)))))
 :hints (("Goal" :use ((:instance s14-retire-all-observed-winner-bits-match-the-registered-token (env (s14-public-native-base rst rx prior)))
      (:instance s14-retire-all-tape-data-bits-match-the-retained-winner (env (s14-public-native-base rst rx prior)))
      (:instance s14-effect-eight-tape-address-bits-are-the-old-length (env (s14-public-native-base rst rx prior))))
    :in-theory (union-theories '(s14-retire-values-pair s14-effect-tape-pair s14-effect-retire-term-follows-the-fitted-done-edge
       s14-fitted-owner-inputs-known s14-effect-metadata-term s14-fitted-metadata-env svex-env-lookup-of-svex-alist-eval
       (:e s14-physical-reply-metadata-sources) (:e svex-lookup) car-cons cdr-cons) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthm s14-retire-zero-offset (implies (integerp a) (equal (+ a 0) a))))
(defthmd s14-retire-read-and-append-sample-the-same-actual-retained-winner
 (let* ((base (s14-public-native-base rst rx prior)) (pre (s14-public-native-pre prior rst rx)) (env (s14-fitted-metadata-env base))
        (winner (svex-env-lookup "winner" env)))
  (implies (and (bitp rst) (s14-native-legal-control-statep prior) (s14-effect-native-retire-p prior rst rx))
     (and (equal (s14-control-sample :winner pre) winner)
          (equal (s14-effect-observed-tape-event owner pre)
                 (list :write owner (list :tape (svex-env-lookup "length" env)) winner)))))
 :hints (("Goal" :use (s14-retire-winner-terms-are-real-native-metadata s14-retire-real-winner-and-length-are-natural
      s14-uart-legal-native-state-types-the-request-and-the-command-cut
      (:instance s14-effect-compiled-data-and-address-contacts-preserve-every-observer-digit (wires (s14-effect-tape-bits nil)))
      (:instance s14-effect-compiled-data-and-address-contacts-preserve-every-observer-digit (wires (s14-effect-tape-bits t)))
      (:instance s14-effect-compiled-data-and-address-contacts-preserve-every-observer-digit (wires (s14-effect-winner-wires))))
    :in-theory (union-theories '(s14-effect-winner-wires s14-control-sample s14-effect-tape-bits s14-snapshot-classify-strobes
        s14-effect-observed-tape-event s14-lane-address s14-lane-word s14-probe-address (:e nth) (:e assoc-equal) (:e member-equal)
        (:e car) (:e cdr) (:e nfix) (:e bitp) s14-retire-zero-offset natp (:e s14-effect-word-contacts-listed))
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
