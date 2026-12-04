; Bring the joined service state directly to the literal fitted fetch providers.
(in-package "SV")

(include-book "native-joint-effect-coordinates" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-alignment-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-literal-rom-rows" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthmd s14-aligned-original-running-service-supplies-the-literal-fetch-cursor-and-tape-limit
  (let ((rom (acl2::stories260k-fixed-rom)))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run))
      (and (s14-fetch-reference-cursor-aligned-p prior ref)
           (equal (len (acl2::tp-get :tape ref)) (1+ (nth 9 (m5d-vg-cursor-view prior)))))))
  :hints (("Goal"
    :use ((:instance s14-joint-running-effect-cursor-and-transaction-are-the-original
            (rom (acl2::stories260k-fixed-rom)))
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref)))
    :in-theory (union-theories '(s14-fetch-reference-cursor-aligned-p
          s14-joint-public-and-storage-alignment s14-joint-service-agrees
          m5ds-cursor-cache-and-tape m5ds-cache-engine-invariant m5d-active-state-p
          m5d-canonical-running car-cons cdr-cons (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
