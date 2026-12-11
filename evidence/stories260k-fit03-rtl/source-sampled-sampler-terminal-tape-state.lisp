(in-package "SV")
(include-book "source-sampled-sampler-terminal-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-tape-capacity-commit"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-terminal-reply"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-the-terminal-tape-mux-reads-the-measured-winner-and-current-length
  (let ((cut (s03-terminal-tape-cut-inputs pre)))
    (and (equal (svex-env-lookup "done" cut) (s260-pin "done" pre))
         (equal (svex-env-lookup "winner" cut) (s260-pin "winner" pre))
         (equal (svex-env-lookup "slot" (s03-measured-tape-primitive-inputs pre))
                (svex-env-lookup "length" pre))))
  :hints (("Goal"
           :in-theory (enable s03-terminal-tape-cut-inputs s03-measured-tape-primitive-inputs
                              s03-measured-paths s260-pin svex-env-lookup svex-env-fix)))))

(make-event
  (b* ((common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pins ,common))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (next `(mv-nth 0 (s03-work-edge ,env)))
       (tape '(acl2::tp-get :tape sampled))
       (saved '(s03-service-sampler-state prior))
       (choice '(if (acl2::ts-cdf-cross-p (acl2::tp-get :prefix sampled)
                      (acl2::tp-get :row-data sampled) (acl2::tp-get :target sampled))
                   511 (acl2::tp-get :selected sampled)))
       (reference '(mv-nth 0 (acl2::ts-cycle pins edge rom sampled)))
       (base `((equal (car pins) 1) (bitp (cadr pins)) (true-listp ,tape)
               (s03-active-sampler-command-history-state-p prior edge sampled cursor)
               (equal (s03-saved-local-sampler-clock-budget ,saved) 1)
               (s03-physical-core-engines-are-parked-p prior)
               (not (acl2::s03-sampled-reference-receives-clear-p sampled))
               (s03-sampler-numeric-registers-match-p ,saved sampled))))
    `(progn
       (local (defthmd s03-the-related-last-crossing-provides-every-tape-write-input
         (implies (and ,@base)
           (and (equal (svex-env-lookup "done" (s03-terminal-tape-cut-inputs ,pre)) 1)
                (equal (s03-the-measured-capacity-commit-token prior pins) ,choice)
                (unsigned-byte-p 9 ,choice)
                (equal (svex-env-lookup "slot" (s03-measured-tape-primitive-inputs ,pre)) (len ,tape))
                (equal (svex-env-lookup "re" (s03-measured-tape-primitive-inputs ,pre)) 0)
                (s03-cdf-physical-fields-match-reference-p ,pre sampled)
                (equal (acl2::tp-get :row sampled) 511)))
         :hints (("Goal"
                  :use (stories260k-fit03-the-related-last-sampling-pin-establishes-the-physical-terminal-controls
                        (:instance s03-the-terminal-tape-mux-reads-the-measured-winner-and-current-length
                                   (pre ,pre))
                        (:instance s03-live-cdf-clock-reports-done-only-on-row-511-and-selects-the-interval-token
                                   (env ,env))
                        (:instance s03-cdf-evaluation-inputs-are-the-actual-control-and-sampler-contacts
                                   (pre ,pre)))
                  :in-theory (union-theories '(s03-the-measured-capacity-commit-token s03-trained-work-edge
                                               s03-cdf-physical-fields-match-reference-p
                                               (:e unsigned-byte-p) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-related-last-crossing-leaves-the-physical-tape-equal-to-the-reference-successor
         (implies (and ,@base)
           (s03-saved-tape-matches-logical-tape-p (acl2::tp-get :tape ,reference) ,next))
         :hints (("Goal"
                  :use (s03-the-related-last-crossing-provides-every-tape-write-input
                        (:instance stories260k-fit03-a-physical-sample-commit-extends-the-reference-tape-even-at-the-128-token-context-capacity
                                   (tape ,tape))
                        (:instance acl2::s03-the-released-reference-terminal-pin-clock-starts-the-token-frame-and-saves-the-new-state
                                   (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::sampled sampled)))
                  :in-theory (union-theories '(s03-trained-work-edge s03-active-sampler-command-history-state-p
                                               s03-service-command-state-matches-reference-p
                                               s03-cdf-physical-fields-match-reference-p
                                               unsigned-byte-p integer-range-p natp (:e expt) (:e bitp) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
