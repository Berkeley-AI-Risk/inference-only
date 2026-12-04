; Keep the original live entry cursor in the recorded fit14 slot.
(in-package "SV")

(include-book "native-joint-slot-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-effect-coordinates" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-intake-window" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund s14-fitted-slot-entry-cursor-p (prior)
  (let ((view (m5d-vg-cursor-view prior)))
    (and (equal view (m5d-canonical-running view))
         (s14-progress-domain view) (equal (nth 3 view) 0))))

(defund s14-recorded-slot-entry-cursor-p (slot ref)
  (implies (and (acl2::tp-get :plan ref) (posp (acl2::tp-get :age ref)))
    (s14-fitted-slot-entry-cursor-p (car slot))))

(local
 (defthmd s14-running-original-age-zero-has-a-qualified-fitted-slot-entry
   (implies (and (s14-joint-service-agrees rom prior phase ref)
                 (equal (acl2::m5ds-phase pins ref) :run)
                 (zp (acl2::tp-get :age ref)))
     (s14-fitted-slot-entry-cursor-p prior))
   :hints (("Goal"
     :use (s14-joint-running-effect-cursor-and-transaction-are-the-original)
     :in-theory (union-theories '(s14-fitted-slot-entry-cursor-p s14-joint-service-agrees
          m5ds-cursor-cache-and-tape m5ds-cache-engine-invariant m5d-active-state-p
          s14-progress-domain m5d-canonical-running natp zp unsigned-byte-p integer-range-p
          nth (:e nth) (:e zp) (:e binary-+) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-every-actual-service-clock-keeps-the-qualified-slot-entry
  (implies (and (s14-joint-service-agrees rom prior phase ref)
                (acl2::m5ds-exclusive-reference-owner-p ref)
                (s14-recorded-slot-entry-cursor-p slot ref))
    (s14-recorded-slot-entry-cursor-p (s14-fitted-slot-history-next pins prior ref slot)
      (acl2::m5ds-next pins edge rom ref)))
  :hints (("Goal"
    :cases ((zp (acl2::tp-get :age ref)))
    :use (s14-positive-age-original-service-successor-retains-its-slot-fields
          s14-running-original-age-zero-has-a-qualified-fitted-slot-entry)
    :in-theory (union-theories '(s14-recorded-slot-entry-cursor-p
          s14-fitted-slot-history-next posp zp (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-original-instruction-slot-always-includes-age-two
   (< 2 (acl2::m5d-pc-slot pc ell pos))
   :hints (("Goal"
     :in-theory (union-theories '(acl2::m5d-pc-slot acl2::tp-slot member-eq member-equal
                                  (:e endp) (:e equal) (:e <))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-recorded-entry-cursor-and-two-healthy-fetches-qualify-the-actual-intake
  (b* ((entry (car slot))
       (samples (caddr slot))
       (r0 (car samples)) (r1 (cadr samples))
       (view (m5d-vg-cursor-view entry))
       (pc (nth 2 view)) (i (nth 4 view)) (j (nth 5 view)) (k (nth 6 view))
       (ell (nth 7 view)) (pos (nth 8 view)) (limit (nth 9 view)))
    (implies (and (acl2::tp-get :plan ref) (equal (acl2::tp-get :age ref) 2)
                  (s14-fitted-slot-history-p slot prior ref)
                  (s14-recorded-slot-entry-cursor-p slot ref)
                  (s14-reached-arithmetic-interval-p prior (list rx))
                  (m5d-vg-healthy-contacts entry r0)
                  (m5d-vg-healthy-contacts (s14-public-native-high entry 1 r0) r1))
      (and (s14-intake-prefix-p entry r0 r1 rx pc i j k ell pos limit)
           (equal (s14-intake-age-two-state entry r0 r1) prior)
           (equal (m5d-vg-cursor-view prior) (list 1 0 pc 2 i j k ell pos limit)))))
  :hints (("Goal"
    :use ((:instance s14-reached-age-two-slot-supplies-the-qualified-intake-prefix
             (witness slot) (pc (nth 2 (m5d-vg-cursor-view (car slot))))
             (i (nth 4 (m5d-vg-cursor-view (car slot)))) (j (nth 5 (m5d-vg-cursor-view (car slot))))
             (k (nth 6 (m5d-vg-cursor-view (car slot)))) (ell (nth 7 (m5d-vg-cursor-view (car slot))))
             (pos (nth 8 (m5d-vg-cursor-view (car slot)))) (limit (nth 9 (m5d-vg-cursor-view (car slot)))))
          (:instance s14-reached-age-two-slot-history-uses-the-actual-intake-state-and-pin-samples
             (witness slot))
          (:instance s14-intake-legal-released-prefix-reaches-the-actual-issue-view
             (prior (car slot)) (rx0 (car (caddr slot))) (rx1 (cadr (caddr slot))) (rx2 rx)
             (pc (nth 2 (m5d-vg-cursor-view (car slot))))
             (i (nth 4 (m5d-vg-cursor-view (car slot)))) (j (nth 5 (m5d-vg-cursor-view (car slot))))
             (k (nth 6 (m5d-vg-cursor-view (car slot)))) (ell (nth 7 (m5d-vg-cursor-view (car slot))))
             (pos (nth 8 (m5d-vg-cursor-view (car slot)))) (limit (nth 9 (m5d-vg-cursor-view (car slot))))))
    :in-theory (union-theories '(s14-recorded-slot-entry-cursor-p s14-fitted-slot-entry-cursor-p
          s14-original-instruction-slot-always-includes-age-two m5d-canonical-running
          (:e posp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
