; Connect the two literal FETCH records to the common ordered ISSUE intake.
(in-package "SV")

(include-book "native-issue-ordered-intake" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-observer-join" :dir :fit14-intake :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-qualified-fetch-holds-the-original-ram-and-tape
   (let ((next (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom ref))))
     (implies (s14-fetch-qualified-observer-phase-p prior rx ref)
       (and (equal (acl2::tp-get :ram next) (acl2::tp-get :ram ref))
            (equal (acl2::tp-get :tape next) (acl2::tp-get :tape ref)))))
   :hints (("Goal"
     :use s14-fetch-original-clock-advances-age-and-keeps-the-transaction
     :in-theory (union-theories '(s14-fetch-qualified-observer-phase-p)
                                (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-two-literal-fetch-records-supply-the-ordered-intake-and-live-owner-for-issue
  (b* ((rom (acl2::stories260k-fixed-rom))
       (middle (s14-public-native-high prior 1 rx0))
       ((mv ref1 & &) (acl2::tp-cycle (list 1 rx0) edge rom ref))
       ((mv ref2 & &) (acl2::tp-cycle (list 1 rx1) (1+ edge) rom ref1))
       ((mv & gh1) (s14-fetch-observer-rise prior rx0 edge ghost))
       ((mv & gh2) (s14-fetch-observer-rise middle rx1 (1+ edge) gh1))
       (reads0 (s14-intake-ordered-rows pc prior rx0))
       (roles (cadr (nth pc *s14-native-observer-roles*)))
       (tx (acl2::tp-transaction (s14-selected-entry-decoded-op pc i j k ell pos)
            (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref))))
    (implies (and (s14-intake-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit)
                  (s14-fetch-qualified-observer-phase-p prior rx0 ref)
                  (s14-fetch-qualified-observer-phase-p middle rx1 ref1)
                  (s14-fetch-reference-cursor-aligned-p prior ref)
                  (s14-fetch-reference-cursor-aligned-p middle ref1)
                  (equal (car ghost) (acl2::tp-get :owner ref))
                  (s14-fetch-history-fitted-bank-data-p prior rx0 ref)
                  (s14-fetch-history-fitted-bank-data-p middle rx1 ref1)
                  (s14-fetch-history-intake-contacts-p roles (cadr tx) reads0 prior rx0 rx1 rx2))
      (and (equal (acl2::tp-get :age ref2) 2)
           (s14-observer-live-owner-agrees gh2 ref2)
           (s14-issue-ordered-fetch-intake-p prior rx0 rx1 rx2 pc i j k ell pos limit gh2 rom ref2))))
  :hints (("Goal"
    :use (s14-fetch-history-both-observer-fetches-supply-age-two-intake
          s14-fetch-history-age-two-transaction-is-the-actual-original-slot
          (:instance s14-qualified-fetch-holds-the-original-ram-and-tape
            (rx rx0) (rom (acl2::stories260k-fixed-rom)))
          (:instance s14-qualified-fetch-holds-the-original-ram-and-tape
            (rx rx1) (rom (acl2::stories260k-fixed-rom)) (edge (1+ edge))
            (prior (s14-public-native-high prior 1 rx0))
            (ref (mv-nth 0 (acl2::tp-cycle (list 1 rx0) edge (acl2::stories260k-fixed-rom) ref)))))
    :in-theory (union-theories '(s14-issue-ordered-fetch-intake-p s14-observer-live-owner-agrees
           s14-selected-entry-decoded-op (:e equal) (:e zp) (:e binary-+)
           mv-nth (:e mv-nth) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess fertilize generalize eliminate-destructors) :do-not-induct t)))
