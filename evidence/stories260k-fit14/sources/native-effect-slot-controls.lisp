(in-package "SV")
(include-book "native-effect-active-coordinates" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-owner-ghost" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))
(local (acl2::set-slow-alist-action nil))
(defthmd s14-event-original-running-service-establishes-the-actual-public-controls
 (b* ((pre (s14-public-native-pre prior 1 rx)))
  (implies (and (bitp rx) (s14-native-legal-control-statep prior) (s14-effect-old-service-fields-agree prior s)
               (acl2::tp-get :plan s) (not (acl2::tp-get :tx s)) (not (s14-effect-m1-clear-p (s14-m1-received-frame s))))
       (and (equal (svex-env-lookup "chip/service/n216_7" pre) 1) (equal (svex-env-lookup "chip/service/busy_Z" pre) 1)
            (equal (s14-control-sample :busy pre) 1) (equal (s14-control-sample :rst pre) 1) (equal (s14-control-sample :permit pre) 1))))
 :hints (("Goal" :use (s14-effect-five-old-fields-determine-m1-packet-length-and-busy
      s14-effect-actual-released-contacts-follow-fitted-reply-classification
      (:instance s14-uart-legal-native-state-types-the-request-and-the-command-cut (rst 1))
      (:instance s14-effect-two-public-reply-codes-detect-exactly-m1-clear-and-accepted-append (rst 1))
      (:instance s14-effect-real-service-busy-port-is-the-original-modes-bit (base (s14-public-native-base 1 rx prior)))
      (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation (wire "chip/service/busy_Z") (rst 1))
      (:instance s14-effect-actual-before-after-environments (rst 1))
      (:instance s14-effect-observed-control-is-the-fitted-wire-when-known (wire "chip/service/busy_Z") (name :busy) (snapshot (s14-public-native-pre prior 1 rx)))
      (:instance s14-effect-observed-control-is-the-fitted-wire-when-known (wire "chip/service/service_rst_n") (name :rst) (snapshot (s14-public-native-pre prior 1 rx)))
      (:instance s14-effect-observed-control-is-the-fitted-wire-when-known (wire "chip/service/n216_7") (name :permit) (snapshot (s14-public-native-pre prior 1 rx))))
    :in-theory (union-theories '(s14-effect-native-old-busy-pair s14-fitted-metadata-env svex-env-lookup-of-svex-alist-eval
           s14-fitted-owner-inputs-known (:e s14-machine-tables) (:e s14-physical-reply-metadata-sources)
           (:e svex-lookup) (:e car) (:e cdr) (:e assoc-equal) (:e stringp) (:e bitp) car-cons cdr-cons)
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
; At a legal clock, completion requires all three fitted original
; coordinates. The proof compares the native preedge done wire itself.
(defund s14-event-cursor-can-complete (view)
 (and (equal (nth 2 view) 103) (equal (nth 3 view) 7) (equal (nth 4 view) 511)))
(defund s14-event-nonterminal-done-term ()
 (let* ((old (m5d-vg-prior-terms *m5d-vg-cursor-fields*))
        (done (s14-public-pre-contact "chip/service/done_Z")))
  (s14-effect-when-equal (nth 2 old) 103
      (s14-effect-when-equal (nth 3 old) 7 (s14-effect-when-equal (nth 4 old) 511 0 done) done) done)))
(make-event
 (b* ((lhs (s14-event-nonterminal-done-term))
      (proof (s14-public-proof-for-difference (s14-public-bit-difference lhs 0) *s14-native-cursor-non-exp-mask*)))
  (value `(defthmd s14-event-nonterminal-fitted-completion-is-low
   (implies (svex-env-boolmasks-ok env *s14-native-cursor-non-exp-mask*) (equal (svex-eval (s14-event-nonterminal-done-term) env) 0))
   :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree (lhs (s14-event-nonterminal-done-term))
             (rhs 0) (proof ',proof) (masks *s14-native-cursor-non-exp-mask*)))
    :in-theory (union-theories '((:e s14-event-nonterminal-done-term) (:e s14-public-bit-difference)
        (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p) svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))))
(local (defthmd s14-event-cursor-original-terms
 (equal (svexlist-eval (m5d-vg-prior-terms rows) env) (s14-public-read-fields rows env))
 :hints (("Goal" :induct (m5d-vg-prior-terms rows)
   :in-theory (e/d (m5d-vg-prior-terms s14-public-read-fields svexlist-eval) (s14-public-previous-term))))))
(local (defthmd s14-event-cursor-nth-term
 (implies (and (natp i) (< i (len terms)))
    (equal (svex-eval (nth i terms) env) (nth i (svexlist-eval terms env))))
 :hints (("Goal" :induct (nth i terms) :in-theory (enable svexlist-eval nth)))))
(local (defthmd s14-event-cursor-term-names-actual-prior
 (implies (and (natp i) (< i 10))
    (equal (svex-eval (nth i (m5d-vg-prior-terms *m5d-vg-cursor-fields*)) env) (nth i (m5d-vg-cursor-view env))))
 :hints (("Goal" :use ((:instance s14-event-cursor-original-terms (rows *m5d-vg-cursor-fields*))
                     (:instance s14-event-cursor-nth-term (terms (m5d-vg-prior-terms *m5d-vg-cursor-fields*))))
     :in-theory (union-theories '(m5d-vg-cursor-view (:e len) (:e m5d-vg-prior-terms))
              (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd s14-event-observer-sees-no-early-completion-away-from-the-last-instruction-and-lane
 (let ((pre (s14-public-native-pre prior 1 rx)))
  (implies (and (bitp rx) (s14-native-legal-control-statep prior) (s14-native-non-exp-cursor-status-state-known prior)
           (not (s14-event-cursor-can-complete (m5d-vg-cursor-view prior))))
    (and (equal (svex-env-lookup "chip/service/done_Z" pre) 0) (equal (s14-control-sample :done pre) 0))))
 :hints (("Goal" :use ((:instance s14-event-nonterminal-fitted-completion-is-low (env (s14-public-native-base 1 rx prior)))
    (:instance s14-non-exp-cursor-mask-follows-from-fitted-prior-state (rst 1))
    (:instance m5d-vg-view-reads-the-actual-prior-registers (rst 1))
    (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation (wire "chip/service/done_Z") (rst 1))
    (:instance s14-effect-observed-control-is-the-fitted-wire-when-known (wire "chip/service/done_Z") (name :done)
                            (snapshot (s14-public-native-pre prior 1 rx)))
    (:instance s14-effect-actual-before-after-environments (rst 1)))
   :in-theory (union-theories '(s14-event-cursor-can-complete s14-event-nonterminal-done-term s14-event-cursor-term-names-actual-prior
     s14-native-non-exp-cursor-mask-known s14-effect-fit-selects-on-real-four-valued-equality
     svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e natp) (:e <) (:e assoc-equal)
     (:e s14-machine-tables) (:e svex-lookup) (:e car) (:e cdr) (:e stringp) (:e bitp))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
