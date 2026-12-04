(in-package "SV")

(make-event
 (let ((dir (if (acl2::include-book-dir :fit14-v2 state) '(:dir :fit14-v2) nil)))
   (value `(include-book "native-effect-history-phases" ,@dir
                         :uncertified-okp nil :skip-proofs-okp nil
                         :defaxioms-okp nil :ttags :all))))
(include-book "native-intake-writeback-transaction" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund s14-intake-service-retirement-inputs-p
    (entry r0 r1 r2 ticks holds prior rx rom ref even-prior even-edges even-rx)
  (let ((view (m5d-vg-cursor-view prior)))
    (and (equal prior (s14-intake-writeback-prior entry r0 r1 r2 ticks holds))
         (s14-intake-retirement-inputs-p entry r0 r1 r2 ticks holds rx
            (nth 2 view) (nth 4 view) (nth 5 view) (nth 6 view)
            (nth 7 view) (nth 8 view) (nth 9 view)
            (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref)
            even-prior even-edges even-rx))))

(local
 (defthmd s14-intake-valid-slot-keeps-the-original-inflight-transaction
   (implies (acl2::m5d-engine-valid rom ref)
     (equal (s14-scratch-original-txn rom ref) (acl2::m5d-inflight rom ref)))
   :hints (("Goal"
     :in-theory (union-theories '(acl2::m5d-engine-valid s14-scratch-original-txn
                  acl2::m5d-inflight acl2::nfix-when-natp (:e zp) (:e equal))
        (theory 'minimal-theory))
     :do-not-induct t))))

(defthmd s14-intake-running-service-transaction-is-the-literal-cursor-transaction
  (let ((view (m5d-vg-cursor-view prior)))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (equal (acl2::m5ds-phase (list 1 rx) ref) :run))
      (and (acl2::m5d-live-coordinate-p (nth 2 view) (nth 3 view)
              (nth 4 view) (nth 5 view) (nth 6 view) (nth 7 view) (nth 8 view) (nth 9 view))
           (equal (acl2::tp-get :age ref) (nth 3 view))
           (equal (s14-scratch-original-txn rom ref)
                  (acl2::m5d-cursor-transaction (nth 2 view) (nth 4 view) (nth 5 view)
                    (nth 6 view) (nth 7 view) (nth 8 view)
                    (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref))))))
  :hints (("Goal"
    :use (s14-intake-valid-slot-keeps-the-original-inflight-transaction
          (:instance s14-joint-running-effect-cursor-and-transaction-are-the-original
                     (pins (list 1 rx))))
    :in-theory (union-theories '(s14-joint-service-agrees m5ds-cursor-cache-and-tape
                                 m5ds-cache-engine-invariant (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-intake-actual-service-retirement-samples-the-retained-original-word
  (implies (and (s14-joint-service-agrees rom prior phase ref)
                (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                (s14-scratch-original-write-clock rom ref)
                (s14-intake-service-retirement-inputs-p
                  entry r0 r1 r2 ticks holds prior rx rom ref even-prior even-edges even-rx))
    (equal (s14-native-store-result-projection 64 (s14-public-native-pre prior 1 rx))
           (loghead 64 (nth 3 (s14-scratch-original-txn rom ref)))))
  :hints (("Goal"
    :use (s14-intake-running-service-transaction-is-the-literal-cursor-transaction
          (:instance s14-intake-slot-transaction-is-the-literal-original-cursor-transaction
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior)))
            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
            (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior)))
            (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref)))
          (:instance s14-intake-slot-prefix-supplies-its-original-64-bit-retirement-word
            (pc (nth 2 (m5d-vg-cursor-view prior))) (i (nth 4 (m5d-vg-cursor-view prior)))
            (j (nth 5 (m5d-vg-cursor-view prior))) (k (nth 6 (m5d-vg-cursor-view prior)))
            (ell (nth 7 (m5d-vg-cursor-view prior))) (pos (nth 8 (m5d-vg-cursor-view prior)))
            (limit (nth 9 (m5d-vg-cursor-view prior)))
            (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))))
    :in-theory (union-theories '(s14-intake-service-retirement-inputs-p (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
