; Retain the qualified ordinary source words for the actual ISSUE clock.
(in-package "SV")

(include-book "native-joint-v2-token-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-fetched-ordinary-history" :dir :fit14-rom-context
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-v2-scalar-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s14-v2-saved-ordinary-fetch-words-p (prefix)
  (b* (((list & & & & ref & & & fetch & &) prefix))
    (s14-ordinary-fetch-witness-retains-known-words-p fetch ref)))

(defthmd s14-v2-reset-has-no-saved-ordinary-fetch-words
  (s14-v2-saved-ordinary-fetch-words-p (s14-v2-prefix-after-compulsory-reset powerup))
  :hints (("Goal"
    :in-theory (union-theories '(s14-v2-saved-ordinary-fetch-words-p
          s14-ordinary-fetch-witness-retains-known-words-p s14-v2-prefix-after-compulsory-reset
          (:e acl2::tp-get) (:e acl2::tp-reset) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory)))))

(defthmd s14-v2-preserve-the-known-ordinary-words-from-the-actual-first-fetch
  (let ((rom (acl2::stories260k-fixed-rom)))
    (implies (and (s14-v2-prefix-state-p :x probe rom tape prefix)
                  (s14-v2-prefix-storage-origin-p :x powerup prefix)
                  (s14-v2-prefix-tested-scratch-clocks-p powerup prefix)
                  (s14-v2-qualified-scalar-past-list-p *s14-effect-banks* powerup prefix)
                  (s14-v2-saved-ordinary-fetch-words-p prefix)
                  (equal pins (list (car pins) (cadr pins))) (bitp (cadr pins)))
      (s14-v2-saved-ordinary-fetch-words-p (s14-v2-prefix-clock :x pins rom prefix))))
  :hints (("Goal"
    :use ((:instance s14-v2-reached-fetch-has-the-ordinary-old-clock-context (rx (cadr pins)))
          (:instance s14-reached-first-fetch-supplies-known-words-for-every-ordinary-issued-role
             (rx (cadr pins)) (history (caddr (cddddr (cddddr prefix)))))
          (:instance acl2::m5ds-phase-run-has-old-busy
             (acl2::pins pins) (acl2::s (car (cddddr prefix))))
          (:instance s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
             (rom (acl2::stories260k-fixed-rom)) (prior (car prefix)) (phase (cadddr prefix))
             (ref (car (cddddr prefix))))
          (:instance s14-the-recorded-fetch-keeps-its-known-ordinary-words-until-issue
             (rom (acl2::stories260k-fixed-rom)) (prior (car prefix)) (ghost (cadr prefix))
             (edge (caddr prefix)) (ref (car (cddddr prefix))) (fetch (car (cddddr (cddddr prefix))))))
    :in-theory (union-theories '(s14-v2-prefix-state-p s14-joined-service-invariant-p
          s14-joint-defined-scratch-p s14-joint-public-and-storage-alignment
          s14-v2-prefix-storage-origin-p s14-v2-qualified-scalar-past-list-p
          s14-v2-saved-ordinary-fetch-words-p s14-v2-prefix-clock (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
