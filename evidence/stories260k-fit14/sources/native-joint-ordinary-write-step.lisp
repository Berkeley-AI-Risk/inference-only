; On an ordinary write clock, the actual scheduled destination and the
; original result on the 64-bit fitted bus qualify the scratch update.
(in-package "SV")

(include-book "native-joint-scheduled-port-mask" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scratch-measured-port-cases" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-scratch-actual-key" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-original-service-index-list-is-proper
   (true-listp (acl2::tp-indices terms env))
   :hints (("Goal"
     :induct (acl2::tp-indices terms env)
     :in-theory (enable acl2::tp-indices)))))

(local
 (defthmd s14-original-service-store-key-is-proper-and-has-its-instruction-bank
   (let ((dst (s14-scratch-instruction-address arg prior rx)))
     (and (true-listp dst)
          (equal (car dst) (car arg))))
   :hints (("Goal"
     :in-theory (union-theories '(s14-scratch-instruction-address acl2::tp-address
          s14-original-service-index-list-is-proper true-listp car-cons cdr-cons (:e equal))
       (theory 'minimal-theory))))))

(local
 (defthmd s14-a-selected-ordinary-destination-must-be-present
   (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (equal (car arg) bank))
     (consp arg))
   :hints (("Goal"
     :cases ((consp arg))
     :in-theory (union-theories '(assoc-equal (:e car) (:e consp) (:e equal))
       (theory 'minimal-theory))
     :do-not-induct t))))

(defthmd s14-aligned-ordinary-write-clock-qualifies-native-scratch-with-matched-result
  (let* ((rx (cadr pins))
         (view (m5d-vg-cursor-view prior))
         (tx (s14-scratch-original-txn rom ref))
         (dst (nth 2 tx))
         (value (nth 3 tx))
         (bus (s14-native-store-result-projection 64
                (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil)))))
    (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (bitp rx)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (s14-scratch-original-write-clock rom ref)
                  (not (s14-event-cursor-can-complete view))
                  (implies (equal (car dst) bank) (equal bus (loghead 64 value))))
      (s14-scratch-qualified-engine-clock bank prior rx rom ref)))
  :hints (("Goal"
    :use (s14-aligned-running-state-proves-the-fitted-scratch-address-domain
          s14-aligned-running-scratch-destination-is-the-original-transaction-destination
          s14-aligned-running-write-clock-has-the-original-instruction-mask
          (:instance s14-original-service-store-key-is-proper-and-has-its-instruction-bank
            (arg (cadr (s14-scratch-board-instruction prior (cadr pins)))) (rx (cadr pins)))
          (:instance s14-a-selected-ordinary-destination-must-be-present
            (arg (cadr (s14-scratch-board-instruction prior (cadr pins)))))
          (:instance s14-actual-scheduled-store-mask-types-the-scratch-ports-and-selects-its-original-destination
            (rx (cadr pins)) (pc (nth 2 (m5d-vg-cursor-view prior)))
            (upperp (equal (nth 7 (m5d-vg-cursor-view prior)) 4)))
          (:instance s14-fitted-scratch-write-is-approved-from-the-matching-enable-and-original-result
            (rx (cadr pins)) (writing (s14-scratch-original-write-clock rom ref))
            (value (nth 3 (s14-scratch-original-txn rom ref)))))
    :in-theory (union-theories '(s14-sampled-scratch-clock-mask s14-scratch-qualified-engine-clock
         booleanp (:e booleanp) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
