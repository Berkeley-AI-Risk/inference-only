(in-package "SV")
(include-book "source-sampled-clear-record"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-clear-next-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-command-seed-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-complete-physical-clear-input-vector-reconstructs-from-its-measured-words
  (b* ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
       (words (s03-measured-paths *s03-seed-contact-input-paths* pre))
       (seed (acl2::ts-initial (acl2::tp-get :seed sampled))))
    (implies (and (equal (car pins) 1)
                  (equal (s260-pin "clear" pre) 1)
                  (s03-service-command-state-matches-reference-p prior sampled))
      (equal words (list 1 1 (nth 2 words) (nth 3 words) (nth 4 words) (nth 5 words)
                         (car seed) (cadr seed) (nth 8 words) (nth 9 words)))))
  :hints (("Goal"
           :use ((:instance s03-the-work-clock-measures-the-reference-seed-and-generator-from-the-related-saved-state
                            (reference sampled))
                 (:instance s03-reference-initial-generator-is-a-pair-of-unsigned-64-bit-words
                            (seed (acl2::tp-get :seed sampled))))
           :in-theory (union-theories '(s03-measured-paths s260-pin nth car-cons cdr-cons cons-equal
                                        binary-append (:e bitp) (:e nfix) (:e zp) (:e binary-+) (:e endp) (:e svar))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthm stories260k-fit03-clear-from-a-related-command-state-matches-the-clock-and-restores-an-empty-session
  (b* ((common (s260-source-configuration))
       (env (s03-source-edge-environment prior pins common))
       ((mv & pre &) (s03-work-edge env))
       ((mv & configured &) (s03-configured-source-edge prior pins common))
       ((mv next record ghost-next) (s03-observe-sampled-source-edge prior pins edge ghost))
       ((mv ref-next ref-effects commit) (acl2::ts-cycle pins edge rom sampled))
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
      (and (s03-sampled-clock-record-agrees-p rom record ref-next ref-effects commit)
           (s03-saved-transmit-state-matches-reference-p next after (acl2::tp-get :tx ref-next))
           (equal ghost-next nil)
           (s03-service-command-state-matches-reference-p next ref-next)
           (equal (s03-pre-head-saved-cursor next) *s03-sampled-reset-core-cursor*)
           (equal (car (s03-service-sampler-state next)) 0)
           (equal (s03-iterative-engine-saved :divider next) '(0 0 0 0 0 0 0 0 0 0 0))
           (equal (s03-iterative-engine-saved :root next) '(0 0 0 0 0 0 0 0)))))
  :hints (("Goal"
           :use ((:instance s03-the-work-clock-measures-the-binary-reset-input
                            (common (s260-source-configuration)))
                 (:instance s03-the-reference-clear-command-drives-the-actual-serial-reply-and-cancels-the-source
                            (common (s260-source-configuration)))
                 (:instance s03-a-complete-physical-clear-input-vector-reconstructs-from-its-measured-words
                            (common (s260-source-configuration)))
                 (:instance s03-reference-initial-generator-is-a-pair-of-unsigned-64-bit-words
                            (seed (acl2::tp-get :seed sampled)))
                 s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx
                 (:instance s03-the-clear-clock-observer-matches-the-released-reference-edge-and-starts-the-reply
                            (seed-lo (car (acl2::ts-initial (acl2::tp-get :seed sampled))))
                            (seed-hi (cadr (acl2::ts-initial (acl2::tp-get :seed sampled))))
                            (settings (nth 2 (s03-measured-paths *s03-seed-contact-input-paths* (mv-nth 1 (s03-trained-work-edge prior pins)))))
                            (payload (nth 3 (s03-measured-paths *s03-seed-contact-input-paths* (mv-nth 1 (s03-trained-work-edge prior pins)))))
                            (phase (nth 4 (s03-measured-paths *s03-seed-contact-input-paths* (mv-nth 1 (s03-trained-work-edge prior pins)))))
                            (row (nth 5 (s03-measured-paths *s03-seed-contact-input-paths* (mv-nth 1 (s03-trained-work-edge prior pins)))))
                            (lo (nth 8 (s03-measured-paths *s03-seed-contact-input-paths* (mv-nth 1 (s03-trained-work-edge prior pins)))))
                            (hi (nth 9 (s03-measured-paths *s03-seed-contact-input-paths* (mv-nth 1 (s03-trained-work-edge prior pins))))))
                 (:instance stories260k-fit03-released-source-clear-enters-the-matching-empty-session-while-the-receiver-continues
                            (common (s260-source-configuration))
                            (seed-lo (car (acl2::ts-initial (acl2::tp-get :seed sampled))))
                            (seed-hi (cadr (acl2::ts-initial (acl2::tp-get :seed sampled))))
                            (settings (nth 2 (s03-measured-paths *s03-seed-contact-input-paths* (mv-nth 1 (s03-trained-work-edge prior pins)))))
                            (payload (nth 3 (s03-measured-paths *s03-seed-contact-input-paths* (mv-nth 1 (s03-trained-work-edge prior pins)))))
                            (phase (nth 4 (s03-measured-paths *s03-seed-contact-input-paths* (mv-nth 1 (s03-trained-work-edge prior pins)))))
                            (row (nth 5 (s03-measured-paths *s03-seed-contact-input-paths* (mv-nth 1 (s03-trained-work-edge prior pins)))))
                            (lo (nth 8 (s03-measured-paths *s03-seed-contact-input-paths* (mv-nth 1 (s03-trained-work-edge prior pins)))))
                            (hi (nth 9 (s03-measured-paths *s03-seed-contact-input-paths* (mv-nth 1 (s03-trained-work-edge prior pins)))))))
           :in-theory (union-theories '(s03-trained-work-edge s03-service-command-state-matches-reference-p
                                        (:e bitp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
