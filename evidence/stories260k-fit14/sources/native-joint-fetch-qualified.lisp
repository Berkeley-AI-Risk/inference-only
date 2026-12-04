; Supply the observer's FETCH-phase inputs from the joined released service.
(in-package "SV")

(include-book "native-joint-fetch-reference-cut" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-fetch-cursor" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-observer-prefix" :dir :fit14-intake :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s14-the-joined-running-fetch-supplies-the-literal-observer-phase
  (b* ((rom (acl2::stories260k-fixed-rom))
       (pc (nth 2 (m5d-vg-cursor-view prior)))
       (age (nfix (acl2::tp-get :age ref)))
       (rx (cadr pins)))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (s14-joint-service-sample-ready pins rom prior ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (or (equal age 0) (equal age 1))
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (s14-fetch-selected-field-known-p pc age (s14-public-native-base 1 rx prior)))
      (and (s14-fetch-qualified-observer-phase-p prior rx ref)
           (s14-fetch-reference-cursor-aligned-p prior ref))))
  :hints (("Goal"
    :use ((:instance s14-joint-running-clock-supplies-original-effect-owner-and-permit
             (rom (acl2::stories260k-fixed-rom)))
          (:instance s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
             (rom (acl2::stories260k-fixed-rom)))
          s14-aligned-original-running-service-supplies-the-literal-fetch-cursor-and-tape-limit)
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment
          s14-fetch-qualified-observer-phase-p (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
