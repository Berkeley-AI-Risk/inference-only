(in-package "SV")

(include-book "native-public-service-status"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-scalar-winner-service" :dir :fit14-public-scalar
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; The winner-register mask follows from the actual CE. Only that CE asks
; for the original result word. The final 13-edge winner is separately
; reconstructed from the selected entry operands and the real progression.
(defund s14-public-selected-service-words-p (pins rom prior ref)
  (let* ((rx (cadr pins))
         (view (m5d-vg-cursor-view prior)))
    (and (s14-public-divider-contact-p pins prior)
         (s14-public-terminal-issue-contact-p pins rom prior ref)
         (implies (equal (acl2::m5ds-phase pins ref) :run)
           (and (m5d-rkv-healthy-clock prior rx)
                (s14-winner-service-result-cut-p pins rom prior ref)
                (implies (m5d-rkv-store-event (nth 2 view) (nth 3 view))
                  (equal (s14-native-store-result-projection 64 (s14-public-native-pre prior 1 rx))
                         (loghead 64 (nth 3 (acl2::m5d-inflight rom ref))))))))))

(defthmd s14-public-selected-result-cuts-supply-the-literal-clock-data
  (implies (and (s14-public-prefix-control-p rom prior phase ref)
                (s14-public-service-pins-p pins)
                (s14-public-selected-service-words-p pins rom prior ref))
    (s14-public-selected-clock-data-p pins rom prior ref))
  :hints (("Goal"
           :cases ((equal (acl2::m5ds-phase pins ref) :run))
           :use s14-aligned-running-service-clock-derives-the-joined-winner-mask
           :in-theory (union-theories '(s14-public-prefix-control-p s14-public-service-pins-p
                 s14-public-selected-service-words-p s14-public-selected-clock-data-p
                 s14-public-running-contacts-p)
               (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defun s14-public-selected-service-words-through-p (history edge rom prior ref)
  (if (endp history)
      t
    (let ((pins (car history)))
      (and (s14-public-selected-service-words-p pins rom prior ref)
           (s14-public-selected-service-words-through-p (cdr history) (1+ edge) rom
             (s14-public-native-high prior (car pins) (cadr pins))
             (acl2::m5ds-next pins edge rom ref))))))

(defthmd s14-public-finite-result-cuts-supply-the-literal-clock-data
  (implies (and (acl2::tp-pins-p history)
                (s14-public-prefix-control-p rom prior phase ref)
                (s14-public-prefix-status-p prior)
                (s14-terminal-window-witness-p (s14-terminal-window-rank (m5d-vg-cursor-view prior))
                  witness rom prior ref)
                (s14-public-selected-service-words-through-p history edge rom prior ref))
    (s14-public-selected-clock-data-through-p history edge rom prior ref))
  :hints (("Goal" :induct (s14-terminal-window-history history edge rom prior phase ref witness)
           :in-theory (union-theories '(s14-terminal-window-history
                 s14-public-selected-service-words-through-p s14-public-selected-clock-data-through-p
                 endp (:e endp) car-cons cdr-cons)
               (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s14-public-nonempty-pin-history-supplies-the-actual-sample
                 (:instance s14-public-selected-result-cuts-supply-the-literal-clock-data (pins (car history)))
                 (:instance s14-public-clock-advances-the-control-and-terminal-witness (pins (car history)))
                 (:instance s14-public-status-keeps-the-known-masks-at-the-real-successor (pins (car history))))
           :in-theory (union-theories '(s14-terminal-window-history s14-public-selected-service-words-through-p
                 s14-public-selected-clock-data-through-p s14-public-prefix-status-p
                 s14-public-selected-clock-data-p s14-public-clock-provider-p
                 endp (:e endp) car-cons cdr-cons)
               (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-public-actual-uart-and-owner-need-only-the-selected-service-words
  (b* ((prior (s14-public-native-high (s14-native-cold powerup) 0 1))
       (ref (acl2::tp-reset))
       (rom (acl2::stories260k-fixed-rom))
       (records (acl2::stories260k-board-run-from-reset powerup history)))
    (implies (and (acl2::tp-pins-p history)
                  (s14-public-selected-service-words-through-p history 1 rom prior ref))
      (and (s14-joint-service-history-ready history 1 rom prior ref)
           (equal (car records) '(((:uart-tx . 1)) ((:reset))))
           (s14-uart-records-carry-pins (cdr records)
             (s14-original-m1-uart-pin-history history 1 rom ref))
           (s14-observer-live-owner-agrees-through-history history prior nil 1 rom ref))))
  :hints (("Goal"
           :use (s14-public-readiness-uart-and-owner-follow-from-selected-sampled-data
                 s14-public-compulsory-reset-establishes-the-physical-status-masks
                 (:instance s14-public-prefix-compulsory-reset-establishes-control
                   (rom (acl2::stories260k-fixed-rom)))
                 (:instance s14-public-prefix-compulsory-reset-empties-the-terminal-window
                   (rom (acl2::stories260k-fixed-rom)))
                 (:instance s14-public-finite-result-cuts-supply-the-literal-clock-data
                   (edge 1) (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
                   (phase nil) (witness nil) (ref (acl2::tp-reset)) (rom (acl2::stories260k-fixed-rom))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess) :do-not-induct t)))
