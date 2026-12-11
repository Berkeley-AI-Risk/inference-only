(in-package "SV")
(include-book "source-sampled-reset-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parked-core-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-reset-iterative-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-settings-history-invariant"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parser-header"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-reset-fault"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-launch-and-park"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-idle-engine"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-mass-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-settings-deadline"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-tape-capacity"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-uncached-suffix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-reset-numerical"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defund s03-sampled-parked-service-matches-p (saved ghost reference cursor rom)
  (b* ((sampler (s03-service-sampler-state saved))
       (tape (acl2::tp-get :tape reference))
       (cache (nfix (acl2::tp-get :cached reference))))
    (and (not ghost)
         (not (acl2::tp-get :owner reference))
         (not (acl2::tp-get :plan reference))
         (not (acl2::tp-get :phase reference))
         (s03-physical-core-engines-are-parked-p saved)
         (equal (s03-core-saved-fault saved) 0)
         (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider saved))
         (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root saved))
         (s03-typed-sampler-registers-p sampler)
         (equal (car sampler) 0)
         (s03-service-command-state-matches-reference-p saved reference)
         (s03-saved-parser-fields-defined-p saved)
         (s03-saved-settings-payload-matches-reference-p saved reference)
         (acl2::s03-reference-settings-deadline-p reference)
         (s03-seed-word-tuple-defined-p (s03-saved-seed-and-generator saved))
         (s03-saved-transmit-state-matches-reference-p saved cursor (acl2::tp-get :tx reference))
         (true-listp tape) (acl2::m5dp-token-list-p tape)
         (acl2::s03-sampled-tape-capacity-p reference)
         (acl2::s03-sampled-tape-has-an-uncached-suffix-p reference)
         (acl2::m5d-idle-numerical-p reference rom)
         (s03-idle-cache-matches-reference-p cache saved (acl2::tp-get :ram reference)))))

(local (defthmd s03-the-reset-seed-words-are-a-defined-four-word-tuple
  (implies (s03-service-command-state-matches-reference-p saved (acl2::ts-reset))
    (s03-seed-word-tuple-defined-p (s03-saved-seed-and-generator saved)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-service-command-state-matches-reference-p
                                        (:e acl2::ts-reset) (:e acl2::tp-get) (:e acl2::ts-initial)
                                        (:e append) (:e s03-seed-word-tuple-defined-p))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((pin '(list 0 rx))
       (common '(s260-source-configuration))
       (obs `(s03-observe-sampled-source-edge prior ,pin edge ghost))
       (work `(s03-work-edge (s03-source-edge-environment prior ,pin ,common)))
       (next `(mv-nth 0 ,obs))
       (next-ghost `(mv-nth 2 ,obs))
       (reference-clock `(acl2::ts-cycle ,pin edge rom reference))
       (ref-next `(mv-nth 0 ,reference-clock)))
    `(defthmd stories260k-fit03-an-asserted-reset-establishes-the-matched-parked-service-invariant
       (and (s03-sampled-clock-record-agrees-p rom (mv-nth 1 ,obs) ,ref-next
                                               (mv-nth 1 ,reference-clock) (mv-nth 2 ,reference-clock))
            (s03-sampled-parked-service-matches-p ,next ,next-ghost ,ref-next nil rom))
       :hints (("Goal"
                :use (stories260k-fit03-an-asserted-source-reset-matches-the-reference-record-and-establishes-idle-state
                      (:instance s03-the-reset-seed-words-are-a-defined-four-word-tuple (saved ,next))
                      (:instance acl2::s03-a-reference-reset-establishes-the-idle-numerical-invariant-with-an-empty-cache
                                 (acl2::rom rom))
                      acl2::s03-the-sampled-reference-reset-starts-with-a-valid-settings-deadline
                      acl2::s03-a-sampled-reset-establishes-the-uncached-suffix-invariant
                      (:instance s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx (pins ,pin))
                      (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                                 (pins ,pin) (common ,common))
                      (:instance s03-a-sampled-reset-establishes-the-defined-parser-fields-and-deadline (common ,common))
                      (:instance s03-an-asserted-reset-clock-initializes-the-settings-payload-invariant (pins ,pin) (common ,common))
                      (:instance stories260k-fit03-the-asserted-reset-parks-the-actual-core-divider-and-root-busy-registers
                                 (pins ,pin) (common ,common))
                      (:instance s03-the-first-effective-reset-clears-every-saved-divider-and-root-register (common ,common))
                      (:instance s03-the-first-effective-reset-clears-the-saved-core-fault (common ,common))
                      (:instance s03-source-and-local-sampler-clock-vectors-have-the-declared-four-state-widths
                                 (env (mv-nth 0 ,work)))
                      (:instance s03-a-zero-cache-count-needs-no-assumptions-on-old-physical-or-reference-cache-contents
                                 (saved ,next) (ram (acl2::tp-get :ram (acl2::ts-reset)))))
                :in-theory (union-theories '(s03-sampled-parked-service-matches-p s03-trained-work-edge
                                             car-cons (:e acl2::ts-reset) (:e acl2::tp-get)
                                             (:e acl2::m5dp-token-list-p) (:e acl2::s03-sampled-tape-capacity-p)
                                             (:e s03-typed-idle-engine-p)
                                             (:e nfix) (:e len) (:e true-listp) (:e <) (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
