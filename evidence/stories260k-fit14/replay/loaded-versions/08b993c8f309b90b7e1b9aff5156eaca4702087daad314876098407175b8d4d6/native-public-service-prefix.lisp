(in-package "SV")

(include-book "native-public-service-terminal"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-service-v2" :dir :fit14-public-effects
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-history-reset" :dir :fit14-public-effects
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s14-public-clock-provider-p (pins rom prior ref)
  (and (implies (equal (car pins) 1)
         (s14-native-non-exp-cursor-status-state-known prior))
       (s14-public-running-contacts-p pins rom prior ref)
       (s14-public-terminal-issue-contact-p pins rom prior ref)))

; The provider follows the same two physical pin samples and the same
; original service clock as the proof. Its inputs are only fitted contacts.
(defun s14-public-clock-providers-through-p (history edge rom prior ref)
  (if (endp history)
      t
    (let ((pins (car history)))
      (and (s14-public-clock-provider-p pins rom prior ref)
           (s14-public-clock-providers-through-p (cdr history) (1+ edge) rom
             (s14-public-native-high prior (car pins) (cadr pins))
             (acl2::m5ds-next pins edge rom ref))))))

(defthmd s14-public-all-fitted-pin-pairs-select-a-literal-service-phase
  (member-eq (acl2::m5ds-phase pins ref) '(:reset :sending :clear :run :launch :append :idle))
  :hints (("Goal" :in-theory (union-theories '(acl2::m5ds-phase member-equal (:e member-equal))
                                              (theory 'minimal-theory))
                   :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-public-exactly-two-pins-are-their-two-samples
   (implies (and (true-listp pins) (equal (len pins) 2))
            (equal (list (car pins) (cadr pins)) pins))
   :hints (("Goal"
            :cases ((consp pins) (consp (cdr pins)) (consp (cddr pins)))
            :expand ((len pins) (len (cdr pins)) (len (cddr pins))
                     (true-listp pins) (true-listp (cdr pins)) (true-listp (cddr pins)))
            :do-not-induct t))))

(defthmd s14-public-nonempty-pin-history-supplies-the-actual-sample
  (implies (and (acl2::tp-pins-p history) (consp history))
           (and (s14-public-service-pins-p (car history)) (acl2::tp-pins-p (cdr history))))
  :hints (("Goal"
           :use ((:instance s14-public-exactly-two-pins-are-their-two-samples (pins (car history))))
           :in-theory (union-theories '(acl2::tp-pins-p s14-public-service-pins-p
                                         (:e consp) (:e car) (:e cdr))
                         (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-public-clock-advances-the-control-and-terminal-witness
  (b* ((rst (car pins)) (rx (cadr pins))
       (next (s14-public-native-high prior rst rx))
       (next-phase (s14-routed-uart-phase-next prior phase rst rx))
       (next-ref (acl2::m5ds-next pins edge rom ref))
       (next-witness (s14-terminal-window-witness-next pins edge prior ref witness))
       ((mv & pre post) (s14-native-observed-rise prior pins)))
    (implies (and (s14-public-prefix-control-p rom prior phase ref)
                  (s14-public-service-pins-p pins)
                  (s14-public-clock-provider-p pins rom prior ref)
                  (s14-terminal-window-witness-p (s14-terminal-window-rank (m5d-vg-cursor-view prior))
                    witness rom prior ref))
      (and (s14-joint-service-sample-ready pins rom prior ref)
           (s14-public-prefix-control-p rom next next-phase next-ref)
           (s14-terminal-window-witness-p (s14-terminal-window-rank (m5d-vg-cursor-view next))
             next-witness rom next next-ref)
           (equal (svex-env-lookup "uart_tx" (s14-public-native-post prior rst rx))
                  (acl2::tp-tx-pin (acl2::tp-get :tx next-ref)))
           (s14-observer-live-next-plan-contacts-match pins edge rom pre post ref))))
  :hints (("Goal"
           :use (s14-public-prefix-committing-winner-comes-from-the-reached-window
                 s14-public-prefix-clock-advances-control-and-samples-the-original-uart
                 s14-public-prefix-clock-extends-the-terminal-window)
           :in-theory (union-theories '(s14-public-clock-provider-p) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-public-control-induction-derives-readiness-on-every-finite-pin-prefix
  (let ((final (s14-terminal-window-history history edge rom prior phase ref witness)))
    (implies (and (acl2::tp-pins-p history)
                  (s14-public-prefix-control-p rom prior phase ref)
                  (s14-terminal-window-witness-p (s14-terminal-window-rank (m5d-vg-cursor-view prior))
                    witness rom prior ref)
                  (s14-public-clock-providers-through-p history edge rom prior ref))
      (and (s14-joint-service-history-ready history edge rom prior ref)
           (s14-public-prefix-control-p rom (car final) (cadr final) (caddr final))
           (s14-terminal-window-witness-p (s14-terminal-window-rank (m5d-vg-cursor-view (car final)))
             (cadddr final) rom (car final) (caddr final)))))
  :hints (("Goal" :induct (s14-terminal-window-history history edge rom prior phase ref witness)
           :in-theory (union-theories '(s14-terminal-window-history s14-public-clock-providers-through-p
                 s14-joint-service-history-ready endp (:e endp) car-cons cdr-cons)
               (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s14-public-nonempty-pin-history-supplies-the-actual-sample
                 (:instance s14-public-clock-advances-the-control-and-terminal-witness (pins (car history))))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-public-readiness-follows-from-arbitrary-powerup-and-finite-pin-input
  (let ((initial (s14-public-native-high (s14-native-cold powerup) 0 1)))
    (implies (and (acl2::tp-pins-p history)
                  (s14-public-clock-providers-through-p history 1 rom initial (acl2::tp-reset)))
      (s14-joint-service-history-ready history 1 rom initial (acl2::tp-reset))))
  :hints (("Goal"
           :use (s14-public-prefix-compulsory-reset-establishes-control
                 s14-public-prefix-compulsory-reset-empties-the-terminal-window
                 (:instance s14-public-control-induction-derives-readiness-on-every-finite-pin-prefix
                    (edge 1) (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
                    (phase nil) (ref (acl2::tp-reset)) (witness nil)))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-public-finite-prefix-proves-the-posted-uart-and-the-original-owner
  (b* ((prior (s14-public-native-high (s14-native-cold powerup) 0 1))
       (ref (acl2::tp-reset))
       (rom (acl2::stories260k-fixed-rom))
       (records (acl2::stories260k-board-run-from-reset powerup history)))
    (implies (and (acl2::tp-pins-p history)
                  (s14-public-clock-providers-through-p history 1 rom prior ref))
      (and (equal (car records) '(((:uart-tx . 1)) ((:reset))))
           (s14-uart-records-carry-pins (cdr records)
             (s14-original-m1-uart-pin-history history 1 rom ref))
           (s14-observer-live-owner-agrees-through-history history prior nil 1 rom ref))))
  :hints (("Goal"
           :use ((:instance s14-public-readiness-follows-from-arbitrary-powerup-and-finite-pin-input
                    (rom (acl2::stories260k-fixed-rom)))
                 (:instance s14-public-prefix-compulsory-reset-establishes-control
                    (rom (acl2::stories260k-fixed-rom)))
                 (:instance s14-joint-ready-board-records-carry-the-original-uart-from-powerup
                    (rom (acl2::stories260k-fixed-rom)))
                 (:instance s14-all-joint-ready-prefixes-carry-the-actual-original-owner-tag
                    (edge 1) (ref (acl2::tp-reset)) (phase nil) (ghost nil)
                    (rom (acl2::stories260k-fixed-rom))
                    (prior (s14-public-native-high (s14-native-cold powerup) 0 1))))
           :in-theory (union-theories '(s14-public-prefix-control-p s14-joint-public-and-storage-alignment
                 s14-observer-live-owner-agrees
                 (:e acl2::tp-reset) (:e acl2::tp-get) (:e equal) (:e endp) (:e consp) (:e car) (:e cdr))
               (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
