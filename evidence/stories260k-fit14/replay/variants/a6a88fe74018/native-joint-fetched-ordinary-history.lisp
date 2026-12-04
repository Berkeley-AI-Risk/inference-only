; Keep the first FETCH's known ordinary source words until the ISSUE clock.
(in-package "SV")

(include-book "native-joint-fetched-ordinary-words" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-fetch-slot-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthmd s14-the-recorded-fetch-keeps-its-known-ordinary-words-until-issue
  (b* ((age (nfix (acl2::tp-get :age ref)))
       (pc (nth 2 (m5d-vg-cursor-view prior)))
       (roles (cadr (nth pc *s14-native-observer-roles*))))
    (implies (and (acl2::m5ds-exclusive-reference-owner-p ref)
                  (s14-actual-two-fetch-path-p fetch prior ghost edge rom ref)
                  (s14-ordinary-fetch-witness-retains-known-words-p fetch ref)
                  (implies (and (equal (acl2::m5ds-phase pins ref) :run) (equal age 0))
                    (s14-ordinary-fetch-known-source-cells-p roles prior (cadr pins))))
      (s14-ordinary-fetch-witness-retains-known-words-p
        (s14-actual-two-fetch-path-next pins prior ghost edge ref fetch)
        (acl2::m5ds-next pins edge rom ref))))
  :hints (("Goal"
    :cases ((equal (nfix (acl2::tp-get :age ref)) 0)
            (equal (acl2::tp-get :age ref) 1))
    :use (s14-positive-age-original-service-successor-retains-its-slot-fields
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref)))
    :in-theory (union-theories '(s14-ordinary-fetch-witness-retains-known-words-p
          s14-actual-two-fetch-path-p s14-actual-two-fetch-path-next
          member-equal posp nth nfix natp true-listp len
          acl2::nfix-when-natp (:e nth) (:e nfix) (:e posp) (:e zp)
          (:e endp) (:e equal) (:e binary-+) (:e <) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
