; The observer trail consumed at ISSUE is the one from the actual FETCH clocks.
(in-package "SV")

(include-book "native-joint-fetch-slot-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-issue-fetch-bridge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthmd s14-the-recorded-two-fetch-path-supplies-the-issue-intake-and-its-actual-ghost
  (b* (((list entry source source-ghost first-edge r0 r1) witness)
       (rom (acl2::stories260k-fixed-rom))
       (mid (s14-public-native-high entry 1 r0))
       (source1 (acl2::m5ds-next (list 1 r0) first-edge rom source))
       (roles (cadr (nth pc *s14-native-observer-roles*)))
       (tx (acl2::tp-transaction (s14-selected-entry-decoded-op pc i j k ell pos)
             (acl2::tp-get :ram source) rom (acl2::tp-get :tape source))))
    (implies (and (acl2::tp-get :plan ref)
                  (equal (acl2::tp-get :age ref) 2)
                  (s14-actual-two-fetch-path-p witness prior ghost edge rom ref)
                  (s14-intake-prefix-p entry r0 r1 rx pc i j k ell pos limit)
                  (s14-fetch-qualified-observer-phase-p entry r0 source)
                  (s14-fetch-qualified-observer-phase-p mid r1 source1)
                  (s14-fetch-reference-cursor-aligned-p entry source)
                  (s14-fetch-reference-cursor-aligned-p mid source1)
                  (equal (car source-ghost) (acl2::tp-get :owner source))
                  (s14-fetch-history-fitted-bank-data-p entry r0 source)
                  (s14-fetch-history-fitted-bank-data-p mid r1 source1)
                  (s14-fetch-history-intake-contacts-p roles (cadr tx)
                    (s14-intake-ordered-rows pc entry r0) entry r0 r1 rx))
      (and (equal (s14-intake-age-two-state entry r0 r1) prior)
           (s14-observer-live-owner-agrees ghost ref)
           (s14-issue-ordered-fetch-intake-p entry r0 r1 rx pc i j k ell pos limit ghost rom ref))))
  :hints (("Goal"
    :use ((:instance s14-two-literal-fetch-records-supply-the-ordered-intake-and-live-owner-for-issue
             (prior (car witness)) (ref (cadr witness)) (ghost (caddr witness))
             (edge (cadddr witness)) (rx0 (car (cddddr witness)))
             (rx1 (cadr (cddddr witness))) (rx2 rx)))
    :in-theory (union-theories '(s14-actual-two-fetch-path-p s14-released-fetch-step-ghost
          s14-fetch-observer-rise s14-intake-age-two-state acl2::m5ds-next acl2::nfix-when-natp
          mv-nth (:e mv-nth) (:e zp) (:e binary-+) (:e nfix) (:e equal) (:e consp) (:e car) (:e cdr))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
