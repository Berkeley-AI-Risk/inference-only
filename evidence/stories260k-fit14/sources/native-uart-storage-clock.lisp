(in-package "SV")
(include-book "native-uart-routed-owner-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-public-uart-reset-pin" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund s14-routed-uart-phase-next (prior phase rst rx)
  (if (eql rst 1)
      (s14-uart-ghost-next (s14-fitted-transmitter-view prior) phase
                           (s14-fitted-uart-word (s14-public-native-base rst rx prior)))
    nil))

(defund s14-routed-uart-agrees (prior phase ref)
  (and (s14-native-front-agrees-with-original prior ref)
       (s14-uart-m1-state-and-phase-agree prior phase ref)
       (acl2::m5ds-exclusive-reference-owner-p ref)))

(defund s14-fitted-old-busy-and-length-match (prior ref)
  (let ((mode (s14-fitted-public-mode prior)))
    (and (equal (car mode) (if (acl2::tp-get :plan ref) 1 0))
         (equal (caddr mode) (len (acl2::tp-get :tape ref))))))

(local
 (defthmd s14-agreed-uart-phase-supplies-the-real-sending-bit
   (implies (s14-uart-m1-state-and-phase-agree prior phase ref)
     (equal (caar (s14-fitted-transmitter-view prior))
            (if (acl2::tp-get :tx ref) 1 0)))
   :hints (("Goal"
     :use ((:instance s14-uart-ghost-phase-determines-the-physical-sending-register
              (transmitter (s14-fitted-transmitter-view prior))))
     :in-theory (union-theories '(s14-uart-m1-state-and-phase-agree) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-old-uart-and-physical-busy-and-length-determine-the-service-owner
  (implies (and (s14-routed-uart-agrees prior phase ref)
                (s14-fitted-old-busy-and-length-match prior ref))
    (m5ds-old-public-owner-agreement prior ref))
  :hints (("Goal"
    :use (s14-agreed-uart-phase-supplies-the-real-sending-bit)
    :in-theory (union-theories '(s14-routed-uart-agrees s14-fitted-old-busy-and-length-match
              m5ds-old-public-owner-agreement s14-native-front-agrees-with-original nth
              (:e zp) (:e binary-+) (:e car) (:e cdr) car-cons cdr-cons)
              (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-routed-uart-agreement-is-established-on-every-physical-reset
  (implies (bitp rx)
    (and (s14-routed-uart-agrees (s14-public-native-high prior 0 rx) nil (acl2::tp-reset))
         (equal (svex-env-lookup "uart_tx" (s14-public-native-post prior 0 rx)) 1)))
  :hints (("Goal"
    :use (s14-reset-establishes-the-original-full-receiver-and-parser
          s14-native-uart-ghost-is-empty-after-arbitrary-powerup-reset
          s14-native-uart-wire-idles-on-every-compulsory-reset
          acl2::m5ds-reset-establishes-exclusive-reference-service-ownership)
    :in-theory (union-theories '(s14-routed-uart-agrees s14-uart-m1-state-and-phase-agree
               (:e s14-ghost-view) (:e acl2::tp-reset) (:e acl2::tp-get))
             (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-one-binary-clock-preserves-routed-uart-agreement-and-samples-the-original-pin
  (let* ((pins (list rst rx))
         (next (s14-public-native-high prior rst rx))
         (next-ref (acl2::m5ds-next pins edge rom ref)))
    (implies (and (bitp rst) (bitp rx)
                  (implies (equal rst 1)
                    (and (s14-routed-uart-agrees prior phase ref)
                         (s14-fitted-old-busy-and-length-match prior ref)
                         (s14-native-legal-control-statep prior)
                         (m5ds-cache-engine-invariant rom prior ref)
                         (m5ds-terminal-winner-input pins rom prior ref))))
       (and (s14-routed-uart-agrees next (s14-routed-uart-phase-next prior phase rst rx) next-ref)
            (equal (svex-env-lookup "uart_tx" (s14-public-native-post prior rst rx))
                   (acl2::tp-tx-pin (acl2::tp-get :tx next-ref))))))
  :hints (("Goal"
    :cases ((equal rst 1))
    :use (s14-routed-uart-agreement-is-established-on-every-physical-reset
          s14-old-uart-and-physical-busy-and-length-determine-the-service-owner
          (:instance s14-routed-original-state-determines-both-actual-uart-directions (s ref))
          (:instance acl2::m5ds-each-original-service-clock-preserves-exclusive-ownership
             (acl2::pins (list rst rx)) (acl2::s ref) (acl2::edge edge) (acl2::rom rom)))
    :in-theory (union-theories '(s14-routed-uart-agrees s14-routed-uart-phase-next
              acl2::m5ds-next (:e acl2::tp-reset) (:e acl2::tp-get) (:e acl2::tp-tx-pin)
              bitp car-cons cdr-cons (:e equal))
              (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal 2" :in-theory (union-theories '(s14-routed-uart-agrees
              s14-routed-uart-phase-next acl2::m5ds-next acl2::tp-cycle
              (:e acl2::tp-reset) (:e acl2::tp-get) (:e acl2::tp-tx-pin)
              bitp car-cons cdr-cons (:e equal)) (theory 'minimal-theory)))))
