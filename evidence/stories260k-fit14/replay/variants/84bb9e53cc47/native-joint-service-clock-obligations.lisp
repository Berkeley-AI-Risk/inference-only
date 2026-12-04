; One-clock premises shared by the service invariant and the retirement proof.
(in-package "SV")

; A staged replay can reuse the checked effect books at their original paths.
(make-event
 (let ((dir (if (acl2::include-book-dir :fit14-v2 state) '(:dir :fit14-v2) nil)))
   (value
    `(progn
       (include-book "native-cursor-control-join" ,@dir :uncertified-okp nil :skip-proofs-okp nil
                     :defaxioms-okp nil :ttags :all)
       (include-book "native-effect-fetch-total" ,@dir :uncertified-okp nil :skip-proofs-okp nil
                     :defaxioms-okp nil :ttags :all)
       (include-book "routed-kv-cold-history" ,@dir :uncertified-okp nil :skip-proofs-okp nil
                     :defaxioms-okp nil :ttags :all)
       (include-book "routed-service-history" ,@dir :uncertified-okp nil :skip-proofs-okp nil
                     :defaxioms-okp nil :ttags :all)))))

(include-book "native-exp-cursor-known-step" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scratch-defined-m1" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scratch-write-result" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund s14-joined-service-clock-obligations-p (pins rom prior ref)
  (let* ((rst (car pins)) (rx (cadr pins))
         (base (s14-public-native-base rst rx prior))
         (next (s14-public-native-high prior rst rx))
         (service-phase (acl2::m5ds-phase pins ref))
         (view (m5d-vg-cursor-view prior))
         (pc (nth 2 view)) (age (nth 3 view))
         (txn (s14-scratch-original-txn rom ref))
         (dst (nth 2 txn))
         (terminal (s14-event-cursor-can-complete view)))
    (and (equal pins (list rst rx)) (bitp rst) (bitp rx)
         (implies (equal (svex-eval (s14-exp-native-next-request) base) 1)
           (integerp (s14-scalar-actual-word :a t prior)))
         (svex-env-check-boolmasks *s14-cursor-status-without-raw-exp-masks* next)
         (case service-phase
           (:launch (equal (nth 1 view) 0))
           (:run
            (and (implies (or (equal age 2) (equal age 127))
                   (m5d-vg-healthy-contacts prior rx))
                 (s14-native-winner-bits-known next)
                 (m5ds-terminal-winner-input pins rom prior ref)
                 (implies (or (equal age 0) (equal age 1))
                   (s14-fetch-selected-field-known-p pc age base))
                 (implies (or (m5d-rkv-store-event pc age)
                              (and (not terminal) (s14-scratch-original-write-clock rom ref)
                                   (assoc-eq (car dst) acl2::*s14-scratch-layout*)))
                   (equal (s14-native-store-result-projection 64 (s14-public-native-pre prior 1 rx))
                          (loghead 64 (nth 3 txn))))))
           (otherwise t)))))
