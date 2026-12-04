; Identify the reference at the actual age-two clock of the literal prefix.
(in-package "SV")

(include-book "native-joint-v2-prefix-state" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-fetch-reference-cut" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthmd s14-v2-running-prefix-supplies-the-original-reference-site
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((list prior & & phase ref & & & & & past) prefix)
       (view (m5d-vg-cursor-view prior)))
    (implies (and (s14-v2-prefix-state-p bank probe rom tape prefix)
                  (equal (acl2::m5ds-phase pins ref) :run))
      (and (s14-joint-public-and-storage-alignment rom prior phase ref)
           (s14-fetch-reference-cursor-aligned-p prior ref)
           (equal (len (acl2::tp-get :tape ref)) (1+ (nth 9 view)))
           (equal ref (car (acl2::m5d-reference-cache-shadows-through
                            past 1 rom (acl2::tp-reset) nil nil)))
           (equal (acl2::tp-get :age ref) (nth 3 view))
           (implies (equal (acl2::tp-get :age ref) 2)
             (equal (acl2::tp-get :txn ref) (acl2::m5d-inflight rom ref))))))
  :hints (("Goal"
    :use ((:instance s14-aligned-original-running-service-supplies-the-literal-fetch-cursor-and-tape-limit
             (prior (car prefix)) (phase (cadddr prefix)) (ref (car (cddddr prefix))))
          (:instance s14-joint-running-effect-cursor-and-transaction-are-the-original
             (rom (acl2::stories260k-fixed-rom))
             (prior (car prefix)) (phase (cadddr prefix)) (ref (car (cddddr prefix)))))
    :in-theory (union-theories '(s14-v2-prefix-state-p s14-joined-service-invariant-p
          s14-joint-defined-scratch-p s14-joint-public-and-storage-alignment
          s14-fetch-reference-cursor-aligned-p acl2::m5d-engine-valid
          nfix (:e equal) (:e nfix) (:e zp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
