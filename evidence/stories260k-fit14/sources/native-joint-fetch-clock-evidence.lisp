; Keep the checked FETCH samples for use on the third physical clock.
(in-package "SV")

(include-book "native-joint-fetch-slot-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-fetch-qualified" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-observer-join" :dir :fit14-intake :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s14-checked-fetch-sample-p (prior rx ref)
  (and (s14-fetch-qualified-observer-phase-p prior rx ref)
       (s14-fetch-reference-cursor-aligned-p prior ref)
       (s14-fetch-history-fitted-bank-data-p prior rx ref)
       (m5d-vg-healthy-contacts prior rx)))

(defund s14-checked-two-fetch-samples-p (witness rom ref)
  (b* (((list entry entry-ref entry-ghost entry-edge r0 r1) witness)
       (middle (s14-public-native-high entry 1 r0))
       (middle-ref (acl2::m5ds-next (list 1 r0) entry-edge rom entry-ref))
       (age (acl2::tp-get :age ref)))
    (implies (acl2::tp-get :plan ref)
      (case age
        (1 (and (equal (car entry-ghost) (acl2::tp-get :owner entry-ref))
                (s14-checked-fetch-sample-p entry r0 entry-ref)))
        (2 (and (equal (car entry-ghost) (acl2::tp-get :owner entry-ref))
                (s14-checked-fetch-sample-p entry r0 entry-ref)
                (s14-checked-fetch-sample-p middle r1 middle-ref)))
        (otherwise t)))))

(defthmd s14-the-actual-fetch-path-retains-both-checked-fetch-samples-through-issue
  (b* ((age (nfix (acl2::tp-get :age ref)))
       (next-ref (acl2::m5ds-next pins edge rom ref))
       (next-witness (s14-actual-two-fetch-path-next pins prior ghost edge ref witness)))
    (implies (and (acl2::m5ds-exclusive-reference-owner-p ref)
                  (s14-actual-two-fetch-path-p witness prior ghost edge rom ref)
                  (s14-checked-two-fetch-samples-p witness rom ref)
                  (implies (acl2::tp-get :plan ref)
                    (equal (car ghost) (acl2::tp-get :owner ref)))
                  (implies (and (equal (acl2::m5ds-phase pins ref) :run)
                                (or (equal age 0) (equal age 1)))
                    (s14-checked-fetch-sample-p prior (cadr pins) ref)))
      (s14-checked-two-fetch-samples-p next-witness rom next-ref)))
  :hints (("Goal"
    :cases ((equal (nfix (acl2::tp-get :age ref)) 0)
            (equal (nfix (acl2::tp-get :age ref)) 1))
    :use (s14-positive-age-original-service-successor-retains-its-slot-fields
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref)))
    :in-theory (union-theories '(s14-actual-two-fetch-path-p s14-actual-two-fetch-path-next
          s14-checked-two-fetch-samples-p nfix natp posp nth len true-listp
          (:e zp) (:e nfix) (:e natp) (:e posp) (:e <) (:e binary-+)
          (:e endp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
