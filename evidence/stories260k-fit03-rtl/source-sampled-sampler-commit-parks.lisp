(in-package "SV")
(include-book "source-sampled-sampler-terminal-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-live-sampler-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parked-core-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-busy-command-outputs"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-one-clock-sampler-model-run-is-one-live-edge
  (equal (s03-run-uninterrupted-sampler 1 saved) (s03-live-sampler-edge saved))
  :hints (("Goal"
           :expand ((s03-run-uninterrupted-sampler 1 saved)
                    (:free (state) (s03-run-uninterrupted-sampler 0 state)))
           :in-theory (union-theories '((:e zp) (:e binary-+)) (theory 'minimal-theory))))))

(local (defthmd s03-the-active-final-sampler-pin-has-a-zero-start-and-inactive-write-controls
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (equal (s260-pin "sample_busy" pre) 1)
                  (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
                  (equal (s260-pin "seed_write" pre) 0) (equal (s260-pin "score_write" pre) 0))
      (and (equal (s260-pin "start" pre) 0)
           (s03-source-isolated-sampler-controls-p
             (s03-measured-paths *s03-sampler-service-paths* pre)))))
  :hints (("Goal"
           :use stories260k-fit03-either-physical-busy-contact-disables-append-step-launch-and-seed-write
           :in-theory (union-theories '(s03-source-isolated-sampler-controls-p
                                        s03-measured-paths s260-pin nth car-cons cdr-cons cons-equal
                                        (:e endp) (:e svar) (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pins ,common))
       (next `(mv-nth 0 (s03-work-edge ,env)))
       (saved '(s03-service-sampler-state prior))
       (base `((equal (car pins) 1)
               (s03-active-sampler-command-history-state-p prior edge sampled cursor)
               (equal (s03-saved-local-sampler-clock-budget ,saved) 1)
               (s03-physical-core-engines-are-parked-p prior)
               (not (acl2::s03-sampled-reference-receives-clear-p sampled))
               (s03-sampler-numeric-registers-match-p ,saved sampled))))
    `(defthmd stories260k-fit03-the-related-sampler-commit-clock-releases-the-sampler-and-keeps-the-three-core-engines-parked
       (implies (and ,@base)
         (and (equal (car (s03-service-sampler-state ,next)) 0)
              (s03-typed-sampler-registers-p (s03-service-sampler-state ,next))
              (s03-physical-core-engines-are-parked-p ,next)))
       :hints (("Goal"
                :use (stories260k-fit03-the-related-last-sampling-pin-establishes-the-physical-terminal-controls
                      (:instance s03-the-active-final-sampler-pin-has-a-zero-start-and-inactive-write-controls
                                 (env ,env))
                      (:instance stories260k-fit03-an-active-physical-sampler-clock-with-inactive-writes-is-the-local-data-step
                                 (common ,common))
                      (:instance stories260k-fit03-the-actual-isolated-sampler-budget-counts-every-released-active-edge
                                 (clocks 1) (saved ,saved))
                      (:instance s03-the-one-clock-sampler-model-run-is-one-live-edge (saved ,saved))
                      (:instance s03-source-and-local-sampler-clock-vectors-have-the-declared-four-state-widths
                                 (env ,next))
                      (:instance stories260k-fit03-a-released-clock-without-a-start-keeps-the-three-actual-core-engines-parked
                                 (common ,common)))
                :in-theory (union-theories '(s03-active-sampler-command-history-state-p
                                             (:e natp) (:e <) (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
