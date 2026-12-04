; Join the fitted scratch cases into the literal service-clock invariant.
(in-package "SV")

(include-book "native-joint-running-storage-case" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-ordinary-write-step" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-scratch-service-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund s14-scratch-service-data-p (pins rom prior ref)
  (let* ((rx (cadr pins))
         (view (m5d-vg-cursor-view prior))
         (pc (nth 2 view))
         (age (nth 3 view))
         (tx (s14-scratch-original-txn rom ref))
         (dst (nth 2 tx)))
    (and (bitp rx)
         (implies (equal (acl2::m5ds-phase pins ref) :run)
           (and (s14-native-non-exp-cursor-status-state-known prior)
                (implies (or (equal age 0) (equal age 1))
                  (s14-fetch-selected-field-known-p pc age
                    (s14-public-native-base 1 rx prior)))
                (if (s14-event-cursor-can-complete view)
                    (and (s14-effect-native-retire-p prior 1 rx) (equal dst '(:best)))
                  (implies (and (s14-scratch-original-write-clock rom ref)
                                (assoc-eq (car dst) acl2::*s14-scratch-layout*))
                    (equal (s14-native-store-result-projection 64
                             (s14-public-native-pre prior 1 rx))
                           (loghead 64 (nth 3 tx))))))))))

(local
 (defthmd s14-aligned-original-fetch-clock-qualifies-the-ordinary-scratch-ports
   (let* ((rx (cadr pins)) (view (m5d-vg-cursor-view prior))
          (pc (nth 2 view)) (age (nth 3 view)))
     (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (bitp rx)
                   (s14-joint-public-and-storage-alignment rom prior phase ref)
                   (equal (acl2::m5ds-phase pins ref) :run)
                   (s14-native-non-exp-cursor-status-state-known prior)
                   (or (equal age 0) (equal age 1))
                   (s14-fetch-selected-field-known-p pc age (s14-public-native-base 1 rx prior)))
       (s14-scratch-qualified-engine-clock bank prior rx rom ref)))
   :hints (("Goal"
     :use (s14-aligned-running-state-proves-the-fitted-scratch-address-domain
           s14-aligned-running-fetch-clock-has-the-original-instruction-mask
           s14-aligned-fetch-is-not-an-original-writeback-clock
           (:instance s14-actual-scheduled-fetch-mask-types-the-scratch-ports-and-disables-all-their-writes
             (rx (cadr pins))
             (layer (s14-fetch-site-layer (m5d-vg-cursor-view prior)))
             (site (s14-fetch-determined-site (nth 2 (m5d-vg-cursor-view prior))
                       (nth 3 (m5d-vg-cursor-view prior)) prior (cadr pins)))))
     :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-sampled-scratch-clock-mask
          s14-scratch-qualified-engine-clock s14-scratch-approved-write s14-scratch-active-destination
          s14-scratch-word-port car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-terminal-scratch-qualification-is-independent-of-the-best-value
   (let ((rx (cadr pins)))
     (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (bitp rx)
                   (s14-native-legal-control-statep prior)
                   (s14-effect-native-retire-p prior 1 rx)
                   (equal (nth 2 (s14-scratch-original-txn rom ref)) '(:best)))
       (s14-scratch-qualified-engine-clock bank prior rx rom ref)))
   :hints (("Goal"
     :use s14-a-terminal-clock-leaves-ordinary-scratch-ports-quiet
     :in-theory (union-theories '(s14-scratch-qualified-engine-clock s14-scratch-approved-write
           s14-scratch-active-destination s14-scratch-word-port car-cons cdr-cons
           (:e assoc-equal) (:e true-listp) (:e car) (:e equal))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-original-scratch-write-sample-is-the-public-pre-snapshot
   (equal (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil))
          (s14-public-native-pre prior 1 rx))
   :hints (("Goal"
     :in-theory (union-theories '(s14-public-native-pre s14-native-observed-rise
          s14-half-clock-has-pair-shape mv-nth (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-aligned-scratch-service-clock-needs-only-the-selected-data-and-controls
  (implies (and (assoc-eq bank acl2::*s14-scratch-layout*)
                (s14-joint-public-and-storage-alignment rom prior phase ref)
                (equal (acl2::m5ds-phase pins ref) :run)
                (s14-scratch-service-data-p pins rom prior ref))
    (s14-scratch-qualified-engine-clock bank prior (cadr pins) rom ref))
  :hints (("Goal"
    :use (s14-aligned-original-fetch-clock-qualifies-the-ordinary-scratch-ports
          s14-aligned-ordinary-write-clock-qualifies-native-scratch-with-matched-result
          s14-aligned-nonfetch-nonwrite-clock-is-interior-or-offslot
          s14-a-quiet-running-storage-clock-preserves-ordinary-scratch
          s14-terminal-scratch-qualification-is-independent-of-the-best-value
          (:instance s14-original-scratch-write-sample-is-the-public-pre-snapshot (rx (cadr pins))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment
          s14-scratch-service-data-p (:e member-equal) member-equal (:e equal)
          (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-serial-preparation-keeps-the-original-scratch-transaction-and-write-clock
   (let ((prepared (acl2::m5ds-serial-prepared rx ref)))
     (and (equal (s14-scratch-original-txn rom prepared) (s14-scratch-original-txn rom ref))
          (equal (s14-scratch-original-write-clock rom prepared)
                 (s14-scratch-original-write-clock rom ref))))
   :hints (("Goal"
     :in-theory (union-theories '(s14-scratch-original-txn s14-scratch-original-write-clock
          acl2::m5ds-serial-preparation-preserves-original-engine-registers
          (:e member-equal) (:e equal))
       (theory 'minimal-theory))
     :do-not-induct t))))

(defthmd s14-aligned-scratch-service-data-qualifies-the-literal-service-storage-step
  (implies (and (assoc-eq bank acl2::*s14-scratch-layout*)
                (s14-joint-public-and-storage-alignment rom prior phase ref)
                (s14-scratch-service-data-p pins rom prior ref))
    (s14-scratch-service-write-ready-p bank pins prior rom ref))
  :hints (("Goal"
    :use (s14-aligned-scratch-service-clock-needs-only-the-selected-data-and-controls
          (:instance s14-serial-preparation-keeps-the-original-scratch-transaction-and-write-clock
            (rx (cadr pins))))
    :in-theory (union-theories '(s14-scratch-service-write-ready-p s14-scratch-service-data-p
          s14-scratch-qualified-engine-clock (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
