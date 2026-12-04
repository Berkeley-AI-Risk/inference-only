; Preserve the selected ISSUE inputs for the later physical retirement.
(in-package "SV")

(include-book "native-joint-slot-position" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-retirement-guarded" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-intake-window" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s14-fitted-slot-issue-data-p (entry samples coordinates rom ram tape)
  (b* (((list r0 r1 r2) samples)
       ((list pc i j k ell pos limit) coordinates))
    (and (s14-intake-transaction-prefix-p entry r0 r1 r2 pc i j k ell pos limit ram rom tape)
         (s14-physical-selected-retirement-inputs-p
           (s14-intake-age-two-state entry r0 r1) r2 pc i j k ell pos ram rom tape))))

(defund s14-fitted-issued-slot-data-p (witness rom prior ref)
  (b* (((list entry & samples) witness)
       (age (acl2::tp-get :age ref)))
    (implies (and (acl2::tp-get :plan ref) (posp age) (<= 3 age))
      (s14-fitted-slot-issue-data-p entry (take 3 samples)
        (s14-fitted-slot-coordinates (m5d-vg-cursor-view prior))
        rom (acl2::tp-get :ram ref) (acl2::tp-get :tape ref)))))

(local
 (defthmd s14-three-completed-issue-samples-are-unchanged-by-a-later-clock
   (implies (and (true-listp samples) (<= 3 (len samples)))
     (equal (take 3 (append samples (list rx))) (take 3 samples)))
   :hints (("Goal"
     :cases ((equal (len samples) 3))
     :in-theory (enable acl2::take-of-append)
     :do-not-induct t))))

(local
 (defthmd s14-a-successor-after-issue-had-a-positive-original-age
   (implies (<= 3 (+ 1 (nfix age)))
     (and (posp age) (<= 2 age)
          (implies (not (equal age 2)) (<= 3 age))))
   :hints (("Goal" :in-theory (enable nfix)))))

(defthmd s14-literal-service-clock-carries-the-verified-issue-inputs
  (b* ((rx (cadr pins))
       (next (s14-public-native-high prior (car pins) rx))
       (next-ref (acl2::m5ds-next pins edge rom ref)))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (s14-joint-service-sample-ready pins rom prior ref)
                  (acl2::m5ds-exclusive-reference-owner-p ref)
                  (s14-fitted-slot-history-p witness prior ref)
                  (s14-fitted-issued-slot-data-p witness rom prior ref)
                  (implies (and (equal (acl2::m5ds-phase pins ref) :run)
                                (equal (acl2::tp-get :age ref) 2))
                    (s14-fitted-slot-issue-data-p (car witness) (take 3 (append (caddr witness) (list rx)))
                      (s14-fitted-slot-coordinates (m5d-vg-cursor-view prior))
                      rom (acl2::tp-get :ram ref) (acl2::tp-get :tape ref))))
      (s14-fitted-issued-slot-data-p (s14-fitted-slot-history-next pins prior ref witness)
        rom next next-ref)))
  :hints (("Goal"
    :cases ((equal (acl2::tp-get :age ref) 2) (zp (acl2::tp-get :age ref)))
    :use (s14-positive-age-original-service-successor-retains-its-slot-fields
          s14-original-positive-successor-age-keeps-the-actual-slot-coordinates
          (:instance s14-a-successor-after-issue-had-a-positive-original-age
             (age (acl2::tp-get :age ref)))
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref))
          (:instance s14-three-completed-issue-samples-are-unchanged-by-a-later-clock
            (samples (caddr witness)) (rx (cadr pins))))
    :in-theory (union-theories '(s14-fitted-issued-slot-data-p s14-fitted-slot-history-p
          s14-fitted-slot-history-next acl2::nfix-when-natp acl2::nfix-when-not-natp
          zp posp natp (:e posp) (:e equal) (:e binary-+) (:e <) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-the-recorded-issue-data-supplies-the-original-retirement-result
  (implies (and (s14-joint-service-agrees rom prior phase ref)
                (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                (s14-scratch-original-write-clock rom ref)
                (s14-fitted-slot-history-p witness prior ref)
                (s14-fitted-issued-slot-data-p witness rom prior ref)
                (s14-reached-arithmetic-interval-p prior (list rx)))
    (equal (s14-native-store-result-projection 64 (s14-public-native-pre prior 1 rx))
           (loghead 64 (nth 3 (acl2::tp-get :txn ref)))))
  :hints (("Goal"
    :use (s14-recorded-slot-with-real-selected-engine-guards-supplies-the-retirement-word
          s14-intake-write-clock-uses-the-retained-original-transaction
          (:instance s14-joint-running-effect-cursor-and-transaction-are-the-original
            (pins (list 1 rx))))
    :in-theory (union-theories '(s14-fitted-issued-slot-data-p s14-fitted-slot-issue-data-p
          s14-fitted-slot-coordinates acl2::car-of-take acl2::second-of-take acl2::third-of-take
          (:e nfix) (:e binary-+) (:e posp) (:e <) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
