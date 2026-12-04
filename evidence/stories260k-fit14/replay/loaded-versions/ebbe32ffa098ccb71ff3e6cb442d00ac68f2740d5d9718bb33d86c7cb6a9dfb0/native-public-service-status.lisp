(in-package "SV")

(include-book "native-public-service-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-iterative-status-successor" :dir :fit14-public-core
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s14-public-prefix-status-p (prior)
  (and (s14-native-non-exp-cursor-status-state-known prior)
       (s14-slow-extra-registers-known prior)))

; The denominator has to be binary only when the actual load term is high.
; The non-EXP and iterative status bits themselves are derived through reset
; and the physical successor, including on released parked clocks.
(defund s14-public-divider-contact-p (pins prior)
  (implies (equal (car pins) 1)
    (s14-divider-request-denominator-known
      (s14-public-native-base 1 (cadr pins) prior))))

(defthmd s14-public-status-keeps-the-known-masks-at-the-real-successor
  (implies (and (s14-public-service-pins-p pins)
                (s14-public-prefix-control-p rom prior phase ref)
                (s14-public-prefix-status-p prior)
                (s14-public-divider-contact-p pins prior))
    (s14-public-prefix-status-p (s14-public-native-high prior (car pins) (cadr pins))))
  :hints (("Goal"
           :cases ((equal (car pins) 1))
           :use (s14-public-prefix-derives-physical-old-busy-length-and-launch-cache
                 (:instance s14-iterative-status-and-counters-are-binary-from-every-physical-reset
                   (rx (cadr pins)))
                 (:instance s14-reached-iterative-status-masks-advance-with-the-public-clock
                   (rst 1) (rx (cadr pins))))
           :in-theory (union-theories '(s14-public-service-pins-p s14-public-prefix-status-p
                 s14-public-divider-contact-p s14-iterative-registers-known bitp
                 (:e bitp) (:e equal) car-cons cdr-cons)
               (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-public-compulsory-reset-establishes-the-physical-status-masks
  (s14-public-prefix-status-p (s14-public-native-high (s14-native-cold powerup) 0 1))
  :hints (("Goal"
           :use ((:instance s14-iterative-status-and-counters-are-binary-from-every-physical-reset
                   (prior (s14-native-cold powerup)) (rx 1)))
           :in-theory (union-theories '(s14-public-prefix-status-p s14-iterative-registers-known (:e bitp))
               (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defund s14-public-selected-clock-data-p (pins rom prior ref)
  (and (s14-public-divider-contact-p pins prior)
       (s14-public-running-contacts-p pins rom prior ref)
       (s14-public-terminal-issue-contact-p pins rom prior ref)))

(defun s14-public-selected-clock-data-through-p (history edge rom prior ref)
  (if (endp history)
      t
    (let ((pins (car history)))
      (and (s14-public-selected-clock-data-p pins rom prior ref)
           (s14-public-selected-clock-data-through-p (cdr history) (1+ edge) rom
             (s14-public-native-high prior (car pins) (cadr pins))
             (acl2::m5ds-next pins edge rom ref))))))

(local
 (defthmd s14-public-status-and-selected-data-supply-the-literal-clock-provider
   (implies (and (s14-public-prefix-status-p prior)
                 (s14-public-selected-clock-data-p pins rom prior ref))
     (s14-public-clock-provider-p pins rom prior ref))
   :hints (("Goal"
            :in-theory (union-theories '(s14-public-prefix-status-p s14-public-selected-clock-data-p
                  s14-public-clock-provider-p)
                (theory 'minimal-theory))))))

(defthmd s14-public-actual-clock-induction-derives-the-needed-status
  (let ((final (s14-terminal-window-history history edge rom prior phase ref witness)))
    (implies (and (acl2::tp-pins-p history)
                  (s14-public-prefix-control-p rom prior phase ref)
                  (s14-public-prefix-status-p prior)
                  (s14-terminal-window-witness-p (s14-terminal-window-rank (m5d-vg-cursor-view prior))
                    witness rom prior ref)
                  (s14-public-selected-clock-data-through-p history edge rom prior ref))
      (and (s14-public-clock-providers-through-p history edge rom prior ref)
           (s14-public-prefix-status-p (car final)))))
  :hints (("Goal" :induct (s14-terminal-window-history history edge rom prior phase ref witness)
           :in-theory (union-theories '(s14-terminal-window-history s14-public-clock-providers-through-p
                 s14-public-selected-clock-data-through-p endp (:e endp) car-cons cdr-cons)
               (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s14-public-nonempty-pin-history-supplies-the-actual-sample
                 (:instance s14-public-status-and-selected-data-supply-the-literal-clock-provider
                    (pins (car history)))
                 (:instance s14-public-clock-advances-the-control-and-terminal-witness (pins (car history)))
                 (:instance s14-public-status-keeps-the-known-masks-at-the-real-successor
                    (pins (car history))))
           :in-theory (union-theories '(s14-terminal-window-history s14-public-clock-providers-through-p
                 s14-public-selected-clock-data-through-p s14-public-selected-clock-data-p
                 endp (:e endp) car-cons cdr-cons)
               (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-public-selected-data-from-powerup-supplies-the-literal-clock-provider
  (let ((prior (s14-public-native-high (s14-native-cold powerup) 0 1)))
    (implies (and (acl2::tp-pins-p history)
                  (s14-public-selected-clock-data-through-p history 1 rom prior (acl2::tp-reset)))
      (s14-public-clock-providers-through-p history 1 rom prior (acl2::tp-reset))))
  :hints (("Goal"
           :use (s14-public-prefix-compulsory-reset-establishes-control
                 s14-public-prefix-compulsory-reset-empties-the-terminal-window
                 s14-public-compulsory-reset-establishes-the-physical-status-masks
                 (:instance s14-public-actual-clock-induction-derives-the-needed-status
                    (edge 1) (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
                    (phase nil) (ref (acl2::tp-reset)) (witness nil)))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-public-readiness-uart-and-owner-follow-from-selected-sampled-data
  (b* ((prior (s14-public-native-high (s14-native-cold powerup) 0 1))
       (ref (acl2::tp-reset))
       (rom (acl2::stories260k-fixed-rom))
       (records (acl2::stories260k-board-run-from-reset powerup history)))
    (implies (and (acl2::tp-pins-p history)
                  (s14-public-selected-clock-data-through-p history 1 rom prior ref))
      (and (s14-joint-service-history-ready history 1 rom prior ref)
           (equal (car records) '(((:uart-tx . 1)) ((:reset))))
           (s14-uart-records-carry-pins (cdr records)
             (s14-original-m1-uart-pin-history history 1 rom ref))
           (s14-observer-live-owner-agrees-through-history history prior nil 1 rom ref))))
  :hints (("Goal"
           :use (s14-public-finite-prefix-proves-the-posted-uart-and-the-original-owner
                 (:instance s14-public-readiness-follows-from-arbitrary-powerup-and-finite-pin-input
                    (rom (acl2::stories260k-fixed-rom)))
                 (:instance s14-public-selected-data-from-powerup-supplies-the-literal-clock-provider
                    (rom (acl2::stories260k-fixed-rom))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess) :do-not-induct t)))
