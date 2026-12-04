; The original service's literal address is the key used by the fitted
; scratch operand and write-port refinements.
(in-package "SV")

(include-book "native-aligned-scratch-domain" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-scratch-decode" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scratch-cold-transaction" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthmd s14-aligned-scratch-address-is-the-literal-original-service-key
  (let ((decoded (acl2::s14-cold-current-decode ref)))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (or (equal arg (cadar decoded)) (member-equal arg (cddar decoded))))
      (equal (s14-scratch-instruction-address arg prior (cadr pins))
             (acl2::tp-address arg (cadr decoded)))))
  :hints (("Goal"
    :use (s14-aligned-running-state-proves-the-fitted-scratch-address-domain
          s14-joint-running-scratch-decoder-agrees-with-the-literal-original-service
          (:instance s14-every-fitted-operand-and-destination-address-agrees-at-the-matching-original-cursor
            (rx (cadr pins)) (env (cadr (acl2::s14-cold-current-decode ref)))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment
         s14-scratch-reached-cursor-agrees s14-scratch-instruction-address
         car-cons cdr-cons (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-valid-original-slot-has-its-literal-transaction-destination
   (implies (acl2::m5d-engine-valid rom ref)
     (acl2::s14-cold-latched-destination ref))
   :hints (("Goal"
     :in-theory (e/d (acl2::m5d-engine-valid acl2::m5d-inflight
                      acl2::s14-cold-latched-destination acl2::s14-cold-decoded-destination
                      acl2::s14-cold-current-decode acl2::tp-transaction)
                    (acl2::tp-get acl2::tp-decode acl2::tp-args acl2::tp-address
                      acl2::tp-count acl2::tp-slot acl2::tp-read acl2::tp-value))
     :do-not-induct t))))

(defthmd s14-aligned-running-scratch-destination-is-the-original-transaction-destination
  (let* ((rx (cadr pins)) (template (s14-scratch-board-instruction prior rx))
         (txn (s14-scratch-original-txn rom ref)))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run))
      (equal (s14-scratch-instruction-address (cadr template) prior rx) (nth 2 txn))))
  :hints (("Goal"
    :use (s14-joint-running-scratch-decoder-agrees-with-the-literal-original-service
          s14-valid-original-slot-has-its-literal-transaction-destination
          (:instance s14-aligned-scratch-address-is-the-literal-original-service-key
            (arg (cadr (s14-scratch-board-instruction prior (cadr pins)))))
          (:instance acl2::s14-actual-issued-or-retained-transaction-has-its-decoded-m1-destination
            (acl2::s ref) (acl2::rom rom))
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref)))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-joint-service-agrees
         m5ds-cursor-cache-and-tape m5ds-cache-engine-invariant
         s14-scratch-reached-cursor-agrees acl2::s14-cold-decoded-destination
         acl2::s14-cold-current-decode car-cons cdr-cons (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
