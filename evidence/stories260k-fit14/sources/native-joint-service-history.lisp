(in-package "SV")
(include-book "native-uart-storage-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "routed-command-cycle" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-uart-m1-board" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

; The remaining numerical obligations depend only on the old physical and
; reference states. The UART ghost phase is derived by the history induction.
(defund s14-joint-service-sample-ready (pins rom prior ref)
  (let ((rst (car pins)) (rx (cadr pins))
        (service-phase (acl2::m5ds-phase pins ref)))
    (and (equal pins (list rst rx)) (bitp rst) (bitp rx)
         (implies (equal rst 1)
           (and (s14-native-legal-control-statep prior)
                (s14-fitted-old-busy-and-length-match prior ref)
                (m5ds-terminal-winner-input pins rom prior ref)
                (case service-phase
                  (:run (m5ds-running-storage-and-health rom prior ref rx))
                  (:launch (and (m5ds-old-public-cache-agreement prior ref)
                                (equal (nth 1 (m5d-vg-cursor-view prior)) 0)))
                  (otherwise t)))))))

(local
 (defthmd s14-joint-service-ready-supplies-cursor-cache-tape-inputs
   (implies (and (s14-routed-uart-agrees prior phase ref)
                 (s14-joint-service-sample-ready pins rom prior ref))
     (m5ds-released-owner-and-engine-inputs pins rom prior ref))
   :hints (("Goal"
     :use (s14-old-uart-and-physical-busy-and-length-determine-the-service-owner)
     :cases ((equal (car pins) 1))
     :in-theory (union-theories '(s14-joint-service-sample-ready m5ds-released-owner-and-engine-inputs
                member-equal (:e equal) (:e car) (:e cdr) car-cons cdr-cons)
              (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)
    ("Subgoal 2"
      :in-theory (union-theories '(s14-joint-service-sample-ready m5ds-released-owner-and-engine-inputs
                  acl2::m5ds-phase member-equal (:e equal) (:e car) (:e cdr) car-cons cdr-cons)
                (theory 'minimal-theory))))))

(defun s14-joint-service-agrees (rom prior phase ref)
  (and (s14-routed-uart-agrees prior phase ref)
       (m5ds-cursor-cache-and-tape rom prior ref)))

(defthmd s14-the-actual-clock-preserves-uart-cursor-cache-and-tape-together
  (let ((rst (car pins)) (rx (cadr pins)))
    (b* ((next (s14-public-native-high prior rst rx))
         (next-phase (s14-routed-uart-phase-next prior phase rst rx))
         (next-ref (acl2::m5ds-next pins edge rom ref)))
      (implies (and (s14-joint-service-agrees rom prior phase ref)
                    (s14-joint-service-sample-ready pins rom prior ref))
        (and (s14-joint-service-agrees rom next next-phase next-ref)
             (equal (svex-env-lookup "uart_tx" (s14-public-native-post prior rst rx))
                    (acl2::tp-tx-pin (acl2::tp-get :tx next-ref)))))))
  :hints (("Goal"
    :use (s14-joint-service-ready-supplies-cursor-cache-tape-inputs
          m5ds-original-service-and-routed-cursor-cache-tape-preserve-every-phase-from-old-fields
          (:instance s14-one-binary-clock-preserves-routed-uart-agreement-and-samples-the-original-pin
             (rst (car pins)) (rx (cadr pins))))
    :in-theory (union-theories '(s14-joint-service-agrees s14-joint-service-sample-ready
                    m5ds-cursor-cache-and-tape car-cons cdr-cons)
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defun s14-joint-service-history-ready (samples edge rom prior ref)
  (if (endp samples) t
    (let ((pins (car samples)))
      (and (s14-joint-service-sample-ready pins rom prior ref)
           (s14-joint-service-history-ready (cdr samples) (1+ edge) rom
              (s14-public-native-high prior (car pins) (cadr pins))
              (acl2::m5ds-next pins edge rom ref))))))

(local
 (defun s14-joint-service-induct (samples edge rom prior phase ref)
   (if (endp samples) (list prior phase ref)
     (let ((pins (car samples)))
       (s14-joint-service-induct (cdr samples) (1+ edge) rom
          (s14-public-native-high prior (car pins) (cadr pins))
          (s14-routed-uart-phase-next prior phase (car pins) (cadr pins))
          (acl2::m5ds-next pins edge rom ref))))))

(defthmd s14-all-ready-finite-samples-preserve-service-storage-and-match-the-original-uart
  (implies (and (s14-joint-service-agrees rom prior phase ref)
                (s14-joint-service-history-ready samples edge rom prior ref))
    (and (m5ds-every-physical-prefix-and-original-state-agree samples edge rom prior ref)
         (equal (s14-native-uart-pin-history samples prior)
                (s14-original-m1-uart-pin-history samples edge rom ref))))
  :hints (("Goal" :induct (s14-joint-service-induct samples edge rom prior phase ref)
    :in-theory (union-theories '(s14-joint-service-induct (:induction s14-joint-service-induct)
      s14-joint-service-history-ready m5ds-every-physical-prefix-and-original-state-agree
      s14-joint-service-agrees s14-native-uart-pin-history s14-original-m1-uart-pin-history
      endp car-cons cdr-cons acl2::m5ds-next mv-nth (:e mv-nth))
      (theory 'minimal-theory)))
   ("Subgoal *1/2"
    :use ((:instance s14-the-actual-clock-preserves-uart-cursor-cache-and-tape-together
            (pins (car samples))))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-compulsory-reset-starts-the-joint-storage-and-uart-history
  (let ((after (s14-public-native-high (s14-native-cold powerup) 0 1))
        (initial (acl2::tp-reset)))
    (implies (s14-joint-service-history-ready history 1 rom after initial)
      (and (m5ds-every-physical-prefix-and-original-state-agree history 1 rom after initial)
           (equal (s14-native-uart-pin-history history after)
                  (s14-original-m1-uart-pin-history history 1 rom initial)))))
  :hints (("Goal"
    :use ((:instance s14-routed-uart-agreement-is-established-on-every-physical-reset
             (prior (s14-native-cold powerup)) (rx 1))
          (:instance m5ds-reset-defines-the-empty-cache-and-tape-for-any-cold-physical-state
             (physical (s14-public-native-high (s14-native-cold powerup) 0 1)))
          (:instance s14-all-ready-finite-samples-preserve-service-storage-and-match-the-original-uart
             (samples history) (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
             (edge 1) (phase nil) (ref (acl2::tp-reset))))
    :in-theory (union-theories '(s14-joint-service-agrees (:e bitp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
