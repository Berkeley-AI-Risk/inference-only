; Use the bank reads and fitted schedule to qualify a complete running FETCH clock.
(in-package "SV")

(include-book "native-joint-v2-fetch-from-prefix" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-v2-running-data" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scalar-prefix-endpoint" :dir :fit14-v2-scalar-endpoint :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defthmd s14-v2-running-fetch-clocks-satisfy-the-common-data-conditions
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((list & & & & ref & & & & & past) prefix)
       (age (nfix (acl2::tp-get :age ref)))
       (initial (s14-public-native-high (s14-native-cold powerup) 0 1)))
    (implies (and (s14-v2-prefix-state-p :x probe rom tape prefix)
                  (s14-v2-prefix-storage-origin-p :x powerup prefix)
                  (s14-v2-prefix-tested-scratch-clocks-p powerup prefix)
                  (s14-v2-literal-prefix-retains-the-token-p prefix)
                  (s14-ordinary-fetch-past-scalar-clocks-p *s14-effect-banks* past powerup)
                  (s14-scalar-literal-clock-history-inputs-p :a past 1 rom initial nil (acl2::tp-reset))
                  (bitp rx) (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (or (equal age 0) (equal age 1)))
      (s14-v2-prefix-selected-clock-data-p (list 1 rx) rom prefix)))
  :hints (("Goal"
    :use (s14-v2-running-clock-satisfies-the-common-data-from-its-phase-providers
          s14-v2-reached-fetch-uses-the-checked-physical-and-reference-words
          (:instance s14-v2-running-prefix-supplies-the-original-reference-site
             (bank :x) (pins (list 1 rx)))
          (:instance s14-aligned-original-running-winner-selects-exactly-pc101-and-pc102-age-seven
             (rom (acl2::stories260k-fixed-rom)) (prior (car prefix)) (phase (cadddr prefix))
             (ref (car (cddddr prefix))) (pins (list 1 rx)))
          (:instance s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
             (rom (acl2::stories260k-fixed-rom)) (prior (car prefix)) (phase (cadddr prefix))
             (ref (car (cddddr prefix))) (pins (list 1 rx)))
          (:instance s14-aligned-fetch-is-not-an-original-writeback-clock
             (rom (acl2::stories260k-fixed-rom)) (prior (car prefix)) (phase (cadddr prefix))
             (ref (car (cddddr prefix))) (pins (list 1 rx))))
    :in-theory (union-theories '(s14-v2-running-provider-data-p s14-joint-public-and-storage-alignment
           s14-fetch-reference-cursor-aligned-p s14-joined-exp-selected-fetch-p
           s14-winner-service-result-cut-p s14-scalar-prefix-winner-clock-p m5d-rkv-store-event
           (:e nfix) acl2::nfix-when-natp (:e natp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
