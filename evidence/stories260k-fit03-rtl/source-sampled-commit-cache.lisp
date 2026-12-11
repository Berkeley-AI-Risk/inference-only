(in-package "SV")
(include-book "source-sampled-commit-parked-command"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-commit-cache"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defund s03-sampled-ready-cache-state-p (saved reference rom)
  (and (acl2::m5d-idle-numerical-p reference rom)
       (s03-idle-cache-matches-reference-p (nfix (acl2::tp-get :cached reference))
                                           saved (acl2::tp-get :ram reference))))

(make-event
  (b* ((rom 'acl2::*s14-trained-rom*)
       (common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pins ,common))
       (source '(mv-nth 0 (s03-observe-sampled-source-edge prior pins edge ghost)))
       (reference `(mv-nth 0 (acl2::ts-cycle pins edge ,rom sampled)))
       (tape '(acl2::tp-get :tape sampled))
       (ram '(acl2::tp-get :ram sampled))
       (base `((equal (car pins) 1) (bitp (cadr pins))
               (s03-related-active-sampler-state-p prior edge ghost sampled cursor)
               (equal (s03-saved-local-sampler-clock-budget (s03-service-sampler-state prior)) 1)
               (not (acl2::s03-sampled-reference-receives-clear-p sampled)))))
    `(progn
       (local (defthmd s03-the-related-last-crossing-holds-the-physical-cache-of-the-computed-tape
         (implies (and ,@base (s03-idle-cache-matches-reference-p (len ,tape) prior ,ram))
           (s03-idle-cache-matches-reference-p (len ,tape) ,source ,ram))
         :hints (("Goal"
                  :use (stories260k-fit03-the-related-last-sampling-pin-establishes-the-physical-terminal-controls
                        (:instance s03-the-measured-core-busy-clear-and-reset-aliases-follow-the-service-contacts
                                   (env ,env))
                        (:instance s03-a-parked-source-clock-preserves-all-previously-required-cache-bits
                                   (pin pins) (ram ,ram)
                                   (cursor (list 1 0 0 0 0 0 0 0 (len ,tape) (len ,tape))))
                        (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                                   (common ,common))
                        s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx)
                  :in-theory (union-theories '(s03-related-active-sampler-state-p
                                               s03-idle-cache-matches-reference-p s03-trained-work-edge
                                               s03-measured-paths s03-head-contact s260-pin cons-equal car-cons cdr-cons
                                               (:e endp) (:e svar))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-related-last-crossing-keeps-the-ready-physical-and-reference-cache-for-the-next-request
         (implies (and ,@base (true-listp ,tape)
                       (acl2::m5d-agree acl2::*m5d-head-writes* ,ram (acl2::m5d-full-ram ,rom ,tape))
                       (s03-idle-cache-matches-reference-p (len ,tape) prior ,ram))
           (and (s03-sampled-ready-cache-state-p ,source ,reference ,rom)
                (equal (acl2::tp-get :cached ,reference) (len ,tape))))
         :hints (("Goal"
                  :use (s03-the-related-final-crossing-has-the-typed-reference-terminal-arguments
                        s03-the-related-last-crossing-holds-the-physical-cache-of-the-computed-tape
                        (:instance acl2::s03-the-released-terminal-reference-clock-keeps-a-ready-cache-for-the-entire-prior-tape
                                   (acl2::pins pins) (acl2::edge edge) (acl2::rom ,rom) (acl2::s sampled)))
                  :in-theory (union-theories '(s03-sampled-ready-cache-state-p nfix (:type-prescription len) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
