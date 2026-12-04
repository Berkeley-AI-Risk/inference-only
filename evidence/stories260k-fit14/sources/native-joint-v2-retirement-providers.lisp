; Use the original retirement result to qualify the actual running clock.
(in-package "SV")

(include-book "native-joint-v2-retirement-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-v2-running-data" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-v2-slot-retained-data" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scalar-prefix-endpoint" :dir :fit14-v2-scalar-endpoint :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-v2-retirement-uses-the-cached-original-transaction
   (let ((age (nfix (acl2::tp-get :age ref))))
     (implies (or (equal age 7) (equal age 127))
       (equal (s14-scratch-original-txn rom ref) (acl2::tp-get :txn ref))))
   :hints (("Goal"
     :in-theory (union-theories '(s14-scratch-original-txn (:e zp) (:e equal))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-v2-the-actual-retirement-pin-proves-the-clock-providers
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((list & & & & ref & & & & & &) prefix)
       (pins (list 1 rx))
       (age (nfix (acl2::tp-get :age ref))))
    (implies (and (s14-v2-prefix-state-p :x probe rom tape prefix)
                  (s14-v2-prefix-keeps-the-issued-operands-p rom prefix)
                  (bitp rx) (equal (acl2::m5ds-phase pins ref) :run)
                  (or (equal age 7) (equal age 127)))
      (s14-v2-prefix-selected-clock-data-p pins rom prefix)))
  :hints (("Goal"
    :use (s14-v2-running-clock-satisfies-the-common-data-from-its-phase-providers
          (:instance s14-v2-actual-running-retirement-clock-supplies-the-store-or-terminal-payload
             (bank :x))
          (:instance s14-v2-retained-issue-data-is-the-exact-current-store-result
             (rom (acl2::stories260k-fixed-rom)))
          (:instance s14-v2-running-prefix-supplies-the-original-reference-site
             (bank :x) (pins (list 1 rx)))
          (:instance s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
             (rom (acl2::stories260k-fixed-rom)) (prior (car prefix)) (phase (cadddr prefix))
             (ref (car (cddddr prefix))) (pins (list 1 rx)))
          (:instance s14-v2-retirement-uses-the-cached-original-transaction
             (rom (acl2::stories260k-fixed-rom)) (ref (car (cddddr prefix))))
          (:instance s14-v2-the-original-final-slot-is-the-literal-write-clock
             (rom (acl2::stories260k-fixed-rom)) (ref (car (cddddr prefix))))
          (:instance s14-v2-cache-write-is-the-original-slot-retirement
             (rom (acl2::stories260k-fixed-rom)) (prior (car prefix)) (phase (cadddr prefix))
             (ref (car (cddddr prefix))))
          (:instance s14-aligned-original-running-winner-selects-exactly-pc101-and-pc102-age-seven
             (rom (acl2::stories260k-fixed-rom)) (prior (car prefix)) (phase (cadddr prefix))
             (ref (car (cddddr prefix))) (pins (list 1 rx))))
    :in-theory (union-theories '(s14-v2-running-provider-data-p s14-winner-service-result-cut-p
          s14-joint-public-and-storage-alignment (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
