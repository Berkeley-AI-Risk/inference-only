(in-package "SV")
(include-book "source-sampled-clear-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-clear-fault"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-launch-and-park"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-clear-cache"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defthm stories260k-fit03-clear-reestablishes-the-cold-cache-invariant-from-an-arbitrary-running-core
  (b* ((common (s260-source-configuration))
       ((mv & pre &) (s03-trained-work-edge prior pins))
       ((mv & configured &) (s03-configured-source-edge prior pins common))
       ((mv next record ghost-next) (s03-observe-sampled-source-edge prior pins edge ghost))
       ((mv reference effects commit) (acl2::ts-cycle pins edge rom sampled))
       (partial (acl2::tp-get :partial sampled))
       (after (s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                                  (s03-reference-transmit-word (s03-transmit-command pre)))))
    (implies (and (equal (car pins) 1) (bitp (cadr pins))
                  (s03-service-command-state-matches-reference-p prior sampled)
                  (not (acl2::tp-get :tx sampled))
                  (acl2::s03-sampled-reference-receives-clear-p sampled)
                  (s03-saved-transmit-state-matches-reference-p prior cursor nil)
                  (s03-physical-packet-header-state-p configured partial physical-wait length
                                                     core-busy sampler-busy (s260-pin "done" pre) winner)
                  (implies (equal (cadr partial) 3)
                           (equal physical-wait (acl2::tp-get :wait sampled))))
      (and (s03-sampled-clock-record-agrees-p rom record reference effects commit)
           (s03-saved-transmit-state-matches-reference-p next after (acl2::tp-get :tx reference))
           (equal ghost-next nil)
           (s03-service-command-state-matches-reference-p next reference)
           (equal (s03-pre-head-saved-cursor next) *s03-sampled-reset-core-cursor*)
           (equal (car (s03-service-sampler-state next)) 0)
           (equal (s03-iterative-engine-saved :divider next) '(0 0 0 0 0 0 0 0 0 0 0))
           (equal (s03-iterative-engine-saved :root next) '(0 0 0 0 0 0 0 0))
           (equal (s03-core-saved-fault next) 0)
           (acl2::m5d-idle-numerical-p reference rom)
           (not (acl2::tp-get :plan reference)) (not (acl2::tp-get :phase reference))
           (s03-idle-cache-matches-reference-p (nfix (acl2::tp-get :cached reference)) next
                                               (acl2::tp-get :ram reference)))))
  :hints (("Goal"
           :use (stories260k-fit03-clear-from-a-related-command-state-matches-the-clock-and-restores-an-empty-session
                 s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx
                 (:instance s03-the-work-clock-measures-the-binary-reset-input
                            (common (s260-source-configuration)))
                 (:instance s03-the-reference-clear-command-drives-the-actual-serial-reply-and-cancels-the-source
                            (common (s260-source-configuration)))
                 (:instance s03-the-measured-clear-clock-resets-the-saved-core-fault
                            (common (s260-source-configuration)))
                 (:instance acl2::s03-the-released-reference-clear-establishes-the-cold-launch-numerical-invariant
                            (acl2::sampled sampled) (acl2::pins pins) (acl2::edge edge) (acl2::rom rom))
                 (:instance s03-a-zero-cache-count-needs-no-assumptions-on-old-physical-or-reference-cache-contents
                            (saved (mv-nth 0 (s03-observe-sampled-source-edge prior pins edge ghost)))
                            (ram (acl2::tp-get :ram (mv-nth 0 (acl2::ts-cycle pins edge rom sampled))))))
           :in-theory (union-theories '(s03-trained-work-edge s03-service-command-state-matches-reference-p
                                        (:e bitp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
