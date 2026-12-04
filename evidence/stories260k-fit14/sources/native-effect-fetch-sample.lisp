(in-package "SV")
(include-book "native-effect-fetch-sites" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-phase-eval" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(defund s14-fetch-source-cursor-p (pc age view)
 (let ((i (nth 4 view)) (j (nth 5 view)) (ell (nth 7 view)) (pos (nth 8 view)))
  (and (equal (nth 0 view) 1) (equal (nth 1 view) 0) (equal (nth 2 view) (nfix pc)) (equal (nth 3 view) (nfix age))
       (natp ell) (< ell 5)
       (cond ((member-equal pc '(38 39)) (and (natp i) (< i 32)))
             ((member-equal pc '(43 51)) (and (natp i) (< i 8) (natp j) (natp pos) (<= j pos))) (t t)))))
(defund s14-fetch-bank-at-board-cut (pc age env)
 (svex-eval (s14-effect-fetch-bank-index (s14-effect-fetch-bank-family pc age)) env))
(defund s14-fetch-reached-site-mask (pc age idx view)
 (s14-effect-fetch-amount pc age (if (eql (nth 7 view) 4) 4 0) (s14-effect-fetch-bank-family pc age) idx))
(local (defthmd s14-fetch-logapp-nonnegative-top
 (implies (natp h) (natp (logapp width lo h)))
 :hints (("Goal" :in-theory (enable logapp natp)))))
(local (defthmd s14-fetch-mask-is-natural
 (natp (s14-effect-fetch-amount pc age layer bank idx))
 :hints (("Goal" :in-theory (union-theories '(s14-effect-fetch-amount s14-service-instruction-read-mask s14-fetch-logapp-nonnegative-top (:e natp)) (theory 'minimal-theory))))))
(local (defthmd s14-fetch-check-active-guard
 (implies (and (equal (svex-eval (s14-public-limit-term 1 (svex-var "service_rst_n")) env) 1)
               (equal (svex-eval (s14-public-pre-contact "chip/service/n216_7") env) 1)
               (s14-fetch-source-cursor-p pc age (m5d-vg-cursor-view env))
               (equal (s14-fetch-bank-at-board-cut pc age env) (nfix idx)))
          (equal (svex-eval (s14-effect-fetch-guard pc age idx) env) 1))
 :hints (("Goal" :in-theory (union-theories '(s14-effect-fetch-guard s14-fetch-source-cursor-p s14-fetch-bank-at-board-cut
        s14-event-routed-conjoin-selected-bit m5d-vg-all s14-event-routed-vg-equal s14-event-routed-vg-less
        s14-event-routed-old-field-of-environment s14-event-routed-eval-int (:type-prescription nfix) natp
        (:e natp) (:e endp) endp (:e integerp) (:e <) car-cons cdr-cons) (theory 'minimal-theory))
        :do-not '(preprocess) :do-not-induct t))))
(local (defthmd s14-fetch-original-mask-at-concrete-layer
 (equal (svex-eval (s14-effect-fetch-expected pc age idx) env)
        (s14-fetch-reached-site-mask pc age idx (m5d-vg-cursor-view env)))
 :hints (("Goal" :use ((:instance s14-event-routed-old-field-of-environment (i 7))
       (:instance s14-fetch-mask-is-natural (layer 4) (bank (s14-effect-fetch-bank-family pc age)))
       (:instance s14-fetch-mask-is-natural (layer 0) (bank (s14-effect-fetch-bank-family pc age))))
   :in-theory (union-theories '(s14-effect-fetch-expected s14-fetch-reached-site-mask
           s14-effect-fit-selects-on-real-four-valued-equality (:e s14-public-previous-term) (:e m5d-vg-prior-terms) (:e nth)
           (:e natp) (:e <) s14-event-routed-eval-int natp (:e integerp))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd s14-fetch-reached-mask-classification
 (equal (s14-snapshot-classify-strobes (s14-fetch-reached-site-mask pc age idx view))
        (s14-fetch-reached-site-mask pc age idx view))
 :hints (("Goal" :in-theory (union-theories '(s14-fetch-reached-site-mask s14-snapshot-classify-strobes s14-fetch-mask-is-natural) (theory 'minimal-theory))))))
(defthmd s14-fetch-all-ninety-four-observed-read-and-write-strobes-follow-the-original-fetch-phase
 (let* ((pc (nth 0 site)) (age (nth 1 site)) (idx (nth 2 site)) (env (s14-public-native-base 1 rx prior))
        (pre (s14-public-native-pre prior 1 rx)) (view (m5d-vg-cursor-view prior)))
  (implies (and (bitp rx) (s14-native-legal-control-statep prior) (s14-native-non-exp-cursor-status-state-known prior)
       (member-equal site *s14-effect-fetch-sites*) (s14-fetch-source-cursor-p pc age view)
       (equal (svex-env-lookup "chip/service/n216_7" pre) 1) (equal (s14-fetch-bank-at-board-cut pc age env) (nfix idx)))
    (equal (s14-sampled-storage-strobes acl2::*s14-native-event-lanes* pre) (s14-fetch-reached-site-mask pc age idx view))))
 :hints (("Goal" :use ((:instance s14-effect-every-real-ordinary-fetch-selects-the-original-all-104-instruction-port-mask
           (env (s14-public-native-base 1 rx prior)))
       (:instance s14-non-exp-cursor-mask-follows-from-fitted-prior-state (rst 1))
       (:instance m5d-vg-view-reads-the-actual-prior-registers (rst 1))
       (:instance s14-uart-base-and-command-cut-share-the-sampled-reset (rst 1))
       (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation (wire "chip/service/n216_7") (rst 1))
       (:instance s14-the-original-94-strobe-observer-is-a-function-of-only-low-clock-board-state (rst 1)))
    :in-theory (union-theories '(s14-effect-fetch-port-pair s14-effect-fit-selects-on-real-four-valued-equality
          s14-fetch-check-active-guard s14-fetch-original-mask-at-concrete-layer s14-fetch-reached-mask-classification
          s14-event-routed-reset-limit-is-the-public-bit s14-event-routed-one-base s14-event-routed-one-pre
          s14-native-non-exp-cursor-mask-known (:e s14-native-strobe-catalog) svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)
          (:e s14-machine-tables) (:e svex-lookup) (:e car) (:e cdr) (:e assoc-equal) (:e bitp) car-cons cdr-cons)
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
