; Supply the running winner conjunct of the shared service clock condition.
(in-package "SV")

(include-book "native-scalar-winner-service" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-service-clock-obligations" :dir :fit14-writeback
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s14-the-fitted-winner-frame-discharges-the-shared-service-clock-winner-clause
  (let* ((rst (car pins)) (rx (cadr pins))
         (base (s14-public-native-base rst rx prior))
         (next (s14-public-native-high prior rst rx))
         (service-phase (acl2::m5ds-phase pins ref))
         (view (m5d-vg-cursor-view prior))
         (pc (nth 2 view)) (age (nth 3 view))
         (txn (s14-scratch-original-txn rom ref))
         (dst (nth 2 txn))
         (terminal (s14-event-cursor-can-complete view)))
    (implies
     (and (equal pins (list rst rx)) (bitp rst) (bitp rx)
          (implies (equal (svex-eval (s14-exp-native-next-request) base) 1)
            (integerp (s14-scalar-actual-word :a t prior)))
          (svex-env-check-boolmasks *s14-cursor-status-without-raw-exp-masks* next)
          (case service-phase
            (:launch (equal (nth 1 view) 0))
            (:run
             (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (s14-winner-service-result-cut-p pins rom prior ref)
                  (implies (or (equal age 2) (equal age 127))
                    (m5d-vg-healthy-contacts prior rx))
                  (m5ds-terminal-winner-input pins rom prior ref)
                  (implies (or (equal age 0) (equal age 1))
                    (s14-fetch-selected-field-known-p pc age base))
                  (implies (or (m5d-rkv-store-event pc age)
                               (and (not terminal) (s14-scratch-original-write-clock rom ref)
                                    (assoc-eq (car dst) acl2::*s14-scratch-layout*)))
                    (equal (s14-native-store-result-projection 64 (s14-public-native-pre prior 1 rx))
                           (loghead 64 (nth 3 txn))))))
            (otherwise t)))
     (s14-joined-service-clock-obligations-p pins rom prior ref)))
  :hints (("Goal"
    :cases ((equal (acl2::m5ds-phase pins ref) :run) (equal (acl2::m5ds-phase pins ref) :launch))
    :use (s14-aligned-running-service-clock-derives-the-joined-winner-mask
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref)))
    :in-theory (union-theories '(s14-joined-service-clock-obligations-p
          (:e bitp) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
