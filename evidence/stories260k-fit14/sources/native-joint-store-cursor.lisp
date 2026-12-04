; Distinguish the actual original writeback clock from every other clock in
; the active slot using the same PC, opcode and age as the fitted board.
(in-package "SV")

(include-book "native-joint-scratch-decode" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-fetch-cursor" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-store-sample" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-valid-original-slot-uses-its-real-inflight-transaction
   (implies (acl2::m5d-engine-valid rom ref)
     (equal (s14-scratch-original-txn rom ref) (acl2::m5d-inflight rom ref)))
   :hints (("Goal"
     :in-theory (union-theories '(acl2::m5d-engine-valid s14-scratch-original-txn
                  acl2::m5d-inflight acl2::nfix-when-natp (:e zp) (:e equal))
        (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-original-transaction-retains-the-decoded-opcode
   (equal (car (acl2::tp-transaction decoded ram rom tape)) (caar decoded))
   :hints (("Goal"
     :in-theory (union-theories '(acl2::tp-transaction car-cons (:e car)
               (:e member-equal) (:e equal))
        (theory 'minimal-theory))))))

(defthmd s14-running-original-transaction-has-the-fitted-instruction-opcode
  (let* ((rx (cadr pins)) (template (s14-scratch-board-instruction prior rx)))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run))
      (equal (car (s14-scratch-original-txn rom ref)) (car template))))
  :hints (("Goal"
    :use (s14-joint-running-scratch-decoder-agrees-with-the-literal-original-service
          s14-valid-original-slot-uses-its-real-inflight-transaction
          (:instance s14-original-transaction-retains-the-decoded-opcode
            (decoded (acl2::s14-cold-current-decode ref))
            (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref)))
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref)))
    :in-theory (union-theories '(s14-joint-service-agrees m5ds-cursor-cache-and-tape
         m5ds-cache-engine-invariant s14-scratch-reached-cursor-agrees
         acl2::m5d-inflight acl2::s14-cold-current-decode
         car-cons cdr-cons (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-fitted-store-age-is-the-last-clock-of-the-original-opcode
   (equal (car (s14-effect-store-site pc))
          (1- (acl2::tp-slot (car (nth pc *s14-pc-insns*)))))
   :hints (("Goal"
     :in-theory (union-theories '(s14-effect-store-site acl2::tp-slot
         member-equal car-cons cdr-cons (:e equal) (:e binary-+))
        (theory 'minimal-theory))))))

(defthmd s14-aligned-running-scratch-write-clock-is-the-exact-fitted-store-age
  (let* ((view (m5d-vg-cursor-view prior)) (pc (nth 2 view)) (age (nth 3 view)))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run))
      (and (equal (s14-scratch-original-write-clock rom ref)
                  (equal age (car (s14-effect-store-site pc))))
           (implies (s14-scratch-original-write-clock rom ref)
              (s14-store-site-cursor-p pc view)))))
  :hints (("Goal"
    :use (s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
          s14-running-original-transaction-has-the-fitted-instruction-opcode
          (:instance s14-fitted-store-age-is-the-last-clock-of-the-original-opcode
            (pc (nth 2 (m5d-vg-cursor-view prior))))
          (:instance s14-physical-scratch-address-counters-are-the-current-cursor-coordinates
            (rx (cadr pins))))
    :in-theory (union-theories '(s14-scratch-original-write-clock s14-scratch-board-instruction
         s14-fetch-source-cursor-p s14-store-site-cursor-p acl2::nfix-when-natp
         nth (:e nth) (:e zp) (:e binary-+) (:e car) (:e cdr)
         car-cons cdr-cons (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
