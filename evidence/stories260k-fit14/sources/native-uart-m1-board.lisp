(in-package "SV")
(include-book "native-uart-m1-record" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-uart-live-owner" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(defun s14-original-m1-uart-pin-history (history edge rom s)
 (if (endp history) nil
  (b* (((mv next-s & &) (acl2::tp-cycle (car history) edge rom s)))
    (cons (acl2::tp-tx-pin (acl2::tp-get :tx next-s))
          (s14-original-m1-uart-pin-history (cdr history) (1+ edge) rom next-s)))))
; Only old control and serial/engine input correspondence is required.  The
; phase of the transmitter and all posted records are derived by induction.
(defun s14-native-m1-owner-history (history prior edge rom s)
 (if (endp history) t
  (b* ((pins (car history)) (rst (car pins)) (rx (cadr pins))
       ((mv next-s & &) (acl2::tp-cycle pins edge rom s)))
   (and (bitp rst) (bitp rx) (s14-native-legal-control-statep prior)
        (implies (and (eql rst 1) (not (acl2::tp-get :tx s)))
                 (s14-uart-m1-live-owner-inputs prior rst rx rom s))
        (s14-native-m1-owner-history (cdr history) (s14-public-native-high prior rst rx) (1+ edge) rom next-s)))))
(local (defun s14-native-m1-linked-serial-induct (history prior phase edge rom s)
 (if (endp history) (list prior phase edge rom s)
  (b* ((pins (car history)) (rst (car pins)) (rx (cadr pins))
       ((mv next-s & &) (acl2::tp-cycle pins edge rom s))
       (next-phase (s14-uart-ghost-next (s14-fitted-transmitter-view prior) phase
                      (s14-fitted-uart-word (s14-public-native-base rst rx prior)))))
    (s14-native-m1-linked-serial-induct (cdr history) (s14-public-native-high prior rst rx)
         next-phase (1+ edge) rom next-s)))))
(defthmd s14-original-m1-transmitter-records-each-native-posted-bit
 (implies (and (s14-uart-m1-state-and-phase-agree prior phase s)
               (s14-native-m1-owner-history history prior edge rom s))
          (equal (s14-native-uart-pin-history history prior) (s14-original-m1-uart-pin-history history edge rom s)))
 :hints (("Goal" :induct (s14-native-m1-linked-serial-induct history prior phase edge rom s)
          :in-theory (union-theories '(s14-native-m1-linked-serial-induct) (theory 'minimal-theory)))
   ("Subgoal *1/1" :in-theory (union-theories '(s14-native-uart-pin-history s14-original-m1-uart-pin-history)
          (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance s14-uart-m1-one-clock-supplies-real-next-phase-and-pin (pins (car history)))
                 (:instance s14-uart-engine-supplies-terminal-information-only-while-it-owns-the-clock
                     (rst (caar history)) (rx (cadar history))))
    :expand ((s14-native-m1-owner-history history prior edge rom s))
    :in-theory (union-theories '(s14-uart-m1-state-and-phase-agree s14-native-m1-owner-history endp bitp s14-original-m1-uart-pin-history
          s14-native-uart-pin-history) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd s14-original-m1-pin-levels-are-all-bits
 (s14-uart-levels-known (s14-original-m1-uart-pin-history history edge rom s))
 :hints (("Goal" :induct (s14-original-m1-uart-pin-history history edge rom s)
     :in-theory (union-theories '(s14-original-m1-uart-pin-history s14-uart-levels-known
         s14-m1-uart-pin-is-always-a-bit endp car-cons cdr-cons (:e s14-uart-levels-known))
           (theory 'minimal-theory))))))
(defthmd s14-compulsory-reset-establishes-the-native-original-m1-transmitter-phase
 (s14-uart-m1-state-and-phase-agree (s14-public-native-high (s14-native-cold powerup) 0 1)
                                     nil (acl2::tp-reset))
 :hints (("Goal" :use ((:instance s14-native-uart-ghost-is-empty-after-arbitrary-powerup-reset
           (prior (s14-native-cold powerup)) (rx 1)))
    :in-theory (union-theories '(s14-uart-m1-state-and-phase-agree (:e s14-ghost-view) (:e acl2::tp-reset)
          (:e acl2::tp-get) (:e bitp)) (theory 'minimal-theory)) :do-not-induct t)))
(defthmd s14-original-m1-uart-field-on-the-actual-board-from-arbitrary-powerup
 (b* ((cold (s14-native-cold powerup)) (after (s14-public-native-high cold 0 1))
      (records (acl2::stories260k-board-run-from-reset powerup history)))
  (implies (s14-native-m1-owner-history history after 1 rom (acl2::tp-reset))
     (and (consp records) (equal (car records) '(((:uart-tx . 1)) ((:reset))))
          (s14-uart-records-carry-pins (cdr records)
             (s14-original-m1-uart-pin-history history 1 rom (acl2::tp-reset))))))
 :hints (("Goal" :use (s14-compulsory-physical-reset-is-the-first-inference-only-record
      s14-compulsory-reset-establishes-the-native-original-m1-transmitter-phase
      (:instance s14-original-m1-transmitter-records-each-native-posted-bit
          (prior (s14-public-native-high (s14-native-cold powerup) 0 1)) (phase nil) (edge 1) (s (acl2::tp-reset)))
      (:instance s14-original-m1-pin-levels-are-all-bits (edge 1) (s (acl2::tp-reset)))
      (:instance s14-native-uart-wire-idles-on-every-compulsory-reset (prior (s14-native-cold powerup)) (rx 1))
      (:instance s14-each-native-record-contains-the-authentic-posted-pin
         (samples (cons '(0 1) history)) (registers (s14-native-cold powerup)) (edge 0) (ghost nil)))
     :expand ((s14-native-uart-pin-history (cons '(0 1) history) (s14-native-cold powerup)))
     :in-theory (union-theories '(acl2::stories260k-board-run-from-reset s14-uart-levels-known s14-uart-records-carry-pins
             endp (:e bitp) (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))
