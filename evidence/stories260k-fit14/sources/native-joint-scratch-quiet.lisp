; Interior, off-slot and terminal clocks hold ordinary fitted scratch memory.
(in-package "SV")

(include-book "native-joint-scheduled-port-mask" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scratch-measured-port-cases" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-ordinary-strobes" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-offslot-strobes" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-retire-sample" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthmd s14-a-quiet-running-storage-clock-preserves-ordinary-scratch
  (let* ((rx (cadr pins)) (view (m5d-vg-cursor-view prior)) (pc (nth 2 view)))
    (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (bitp rx)
                  (s14-native-legal-control-statep prior)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (not (s14-scratch-original-write-clock rom ref))
                  (or (s14-effect-between-port-clocks prior 1 rx)
                      (and (member-equal pc (reverse (s14-native-enable-site-range 104)))
                           (s14-offslot-cursor-p pc view))))
      (s14-scratch-qualified-engine-clock bank prior rx rom ref)))
  :hints (("Goal"
    :use ((:instance s14-typed-native-control-registers-supply-every-owner-input-mask
            (rst 1) (rx (cadr pins)))
          (:instance s14-effect-real-busy-interior-slot-has-no-done-no-memory-reads-and-no-writes
            (rst 1) (rx (cadr pins)))
          (:instance s14-offslot-real-104-site-sample-is-zero-on-the-age-reserved-for-the-other-engine-length
            (pc (nth 2 (m5d-vg-cursor-view prior))) (rx (cadr pins)))
          (:instance s14-a-zero-storage-mask-types-the-idle-scratch-ports (rx (cadr pins))))
    :in-theory (union-theories '(s14-sampled-scratch-clock-mask
          s14-native-legal-control-statep s14-scratch-qualified-engine-clock
          s14-scratch-approved-write s14-scratch-active-destination
          s14-scratch-word-port car-cons cdr-cons (:e bitp) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-terminal-mask-has-no-ordinary-scratch-bits
   (implies (assoc-eq bank acl2::*s14-scratch-layout*)
     (and (not (logbitp (s14-scheduled-scratch-strobe-bit bank nil) *s14-effect-retire-mask*))
          (not (logbitp (s14-scheduled-scratch-strobe-bit bank t) *s14-effect-retire-mask*))))
   :hints (("Goal"
     :in-theory (union-theories '(assoc-equal (:e consp) (:e car) (:e cdr) (:e equal)
          (:e s14-scheduled-scratch-strobe-bit) (:e logbitp) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not-induct t))))

(defthmd s14-a-terminal-clock-leaves-ordinary-scratch-ports-quiet
  (let ((rx (cadr pins)))
    (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (bitp rx)
                  (s14-native-legal-control-statep prior)
                  (s14-effect-native-retire-p prior 1 rx))
      (and (equal (s14-scratch-write-physical-enable bank prior rx) 0)
           (equal (s14-scratch-sampled-read-enable bank prior rx) 0)
           (s14-scratch-port-typedp (caddr (assoc-eq bank acl2::*s14-scratch-layout*))
             (s14-scratch-word-port bank prior rx)))))
  :hints (("Goal"
    :use (s14-terminal-mask-has-no-ordinary-scratch-bits
          (:instance s14-typed-native-control-registers-supply-every-owner-input-mask
            (rst 1) (rx (cadr pins)))
          (:instance s14-retire-every-storage-bank-selects-the-two-transfers
            (rst 1) (rx (cadr pins)))
          (:instance s14-sampled-scratch-clock-mask-sets-the-real-ordinary-enable-bits
            (rx (cadr pins))))
    :in-theory (union-theories '(s14-sampled-scratch-clock-mask
          s14-native-legal-control-statep s14-scratch-port-typedp s14-scratch-word-port
          car-cons cdr-cons (:e natp) (:e bitp) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
