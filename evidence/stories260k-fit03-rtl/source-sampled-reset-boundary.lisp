(in-package "SV")
(include-book "source-sampled-reference-reset-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-reset-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-reset-control-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-transmit-reference-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; Reset provides the same base case at startup and when interrupting a
; command. No initialized state is assumed before the asserted reset edge.
(defthm stories260k-fit03-an-asserted-source-reset-matches-the-reference-record-and-establishes-idle-state
  (b* ((pins (list 0 rx))
       ((mv next record ghost-next) (s03-observe-sampled-source-edge prior pins edge ghost))
       ((mv reference-next events commit) (acl2::ts-cycle pins edge rom reference)))
    (and (equal ghost-next nil)
         (equal reference-next (acl2::ts-reset))
         (s03-sampled-clock-record-agrees-p rom record reference-next events commit)
         (s03-service-command-state-matches-reference-p next reference-next)
         (s03-saved-transmit-state-matches-reference-p next nil (acl2::tp-get :tx reference-next))
         (equal (s03-pre-head-saved-cursor next) *s03-sampled-reset-core-cursor*)
         (equal (car (s03-service-sampler-state next)) 0)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-source-reset-record-matches-the-public-reference-cycle
                            (pins (list 0 rx)))
                 (:instance s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx
                            (pins (list 0 rx)))
                 (:instance stories260k-fit03-reset-establishes-the-saved-uart-parser-tape-and-generator-relation
                            (common (s260-source-configuration)))
                 (:instance s03-the-sampled-reset-establishes-the-reference-idle-transmit-state
                            (pins (list 0 rx)) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-the-first-effective-reset-parks-the-actual-core-and-sampler-control-state
                            (pins (list 0 rx)) (common (s260-source-configuration))))
           :in-theory (union-theories '(s03-trained-work-edge car-cons (:e acl2::ts-reset)
                                        (:e acl2::tp-get) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
