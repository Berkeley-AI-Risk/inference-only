(in-package "SV")
(include-book "native-uart-clock-join" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-uart-routed-winner" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "routed-command-masks" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthmd s14-actual-running-uart-completion-and-winner-follow-the-routed-service
  (let* ((pins (list 1 rx))
         (base (s14-public-native-base 1 rx prior))
         (metadata (s14-fitted-metadata-env base)))
    (implies (and (bitp rx) (s14-native-legal-control-statep prior)
                  (equal (acl2::m5ds-phase pins s) :run)
                  (m5ds-cache-engine-invariant rom prior s)
                  (m5d-vg-uncancelled prior rx)
                  (m5ds-terminal-winner-input pins rom prior s))
       (and (equal (svex-env-lookup "done" metadata)
                   (if (s14-m1-terminal-edge rom s) 1 0))
            (implies (s14-m1-terminal-edge rom s)
              (equal (svex-env-lookup "winner" metadata)
                     (s14-m1-terminal-winner rom s))))))
  :hints (("Goal"
     :use ((:instance m5ds-the-original-done-wire-asserts-exactly-when-the-m1-service-commits
               (pins (list 1 rx)) (ref s))
           (:instance m5ds-a-legal-old-public-state-supplies-the-entire-physical-tape-port-domain)
           s14-actual-uart-completion-is-the-routed-tape-done-contact
           s14-actual-uart-winner-is-the-routed-tape-winner
           s14-prepared-original-terminal-commit-supplies-the-literal-uart-winner)
     :in-theory (union-theories '(m5ds-terminal-winner-input m5ds-source-commit
                   (:e equal) car-cons cdr-cons)
                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-an-original-nonclear-engine-owns-its-released-service-clock
  (implies (and (not (acl2::tp-get :tx s)) (acl2::tp-get :plan s)
                (not (s14-clear-frame-p (s14-m1-received-frame s))))
    (equal (acl2::m5ds-phase (list 1 rx) s) :run))
  :hints (("Goal"
   :use ((:instance s14-m1-clear-dispatch (frame (s14-m1-received-frame s))))
   :in-theory (union-theories '(acl2::m5ds-phase acl2::m5ds-frame s14-m1-received-frame
          mv-nth (:e mv-nth) (:e car) (:e cdr) car-cons cdr-cons (:e equal))
       (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-aligned-routed-cursor-and-public-state-supply-the-actual-uart-owner-inputs
  (implies (and (bitp rx) (s14-native-legal-control-statep prior)
                (s14-native-front-agrees-with-original prior s)
                (s14-uart-m1-state-and-phase-agree prior phase s)
                (not (acl2::tp-get :tx s))
                (m5ds-old-public-owner-agreement prior s)
                (m5ds-cache-engine-invariant rom prior s)
                (m5ds-terminal-winner-input (list 1 rx) rom prior s))
       (s14-uart-m1-live-owner-inputs prior 1 rx rom s))
  :hints (("Goal"
    :use (s14-an-original-nonclear-engine-owns-its-released-service-clock
          s14-reached-original-command-chooses-the-actual-fitted-clear-permit
          s14-actual-running-uart-completion-and-winner-follow-the-routed-service)
    :in-theory (union-theories '(m5d-vg-uncancelled s14-uart-m1-live-owner-inputs
                m5ds-old-public-owner-agreement mv-nth (:e mv-nth) (:e equal)
                (:e zp) car-cons cdr-cons)
              (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-routed-original-state-determines-both-actual-uart-directions
  (let* ((pins (list 1 rx))
         (base (s14-public-native-base 1 rx prior))
         (next (s14-public-native-high prior 1 rx))
         (next-s (mv-nth 0 (acl2::tp-cycle pins edge rom s)))
         (phase-next (s14-uart-ghost-next (s14-fitted-transmitter-view prior)
                                         phase (s14-fitted-uart-word base))))
    (implies (and (bitp rx) (s14-native-legal-control-statep prior)
                  (acl2::m5ds-exclusive-reference-owner-p s)
                  (s14-native-front-agrees-with-original prior s)
                  (s14-uart-m1-state-and-phase-agree prior phase s)
                  (m5ds-old-public-owner-agreement prior s)
                  (m5ds-cache-engine-invariant rom prior s)
                  (m5ds-terminal-winner-input pins rom prior s))
       (and (s14-native-front-agrees-with-original next next-s)
            (s14-uart-m1-state-and-phase-agree next phase-next next-s)
            (equal (svex-env-lookup "uart_tx" (s14-public-native-post prior 1 rx))
                   (acl2::tp-tx-pin (acl2::tp-get :tx next-s))))))
  :hints (("Goal"
    :use (s14-aligned-routed-cursor-and-public-state-supply-the-actual-uart-owner-inputs
          s14-released-fit14-clock-refines-both-original-uart-directions)
    :in-theory (union-theories '(m5ds-old-public-owner-agreement) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
