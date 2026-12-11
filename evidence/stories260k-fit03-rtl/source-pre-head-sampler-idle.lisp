(in-package "SV")
(include-book "source-pre-head-score-quiet"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-idle-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-score-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-reset-port"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-an-uncancelled-pre-head-core-clock-measures-release-core-busy-and-no-score-write
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv & pre &) (s03-work-edge env))
       ((mv & sample &) (s03-source-edge env)))
    (implies (and (equal (s03-pre-head-saved-cursor prior) (list 1 0 pc age i j k ell pos limit))
                  (natp pc) (< pc 99) (equal (car pins) 1) (equal (s03-head-contact "cancel" pre) 0))
      (equal (s03-measured-paths '("rst_n" "clear" "core_busy" "score_write") sample) '(1 0 1 0))))
  :hints (("Goal"
           :use (s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge
                 stories260k-fit03-the-core-reset-contact-reads-the-actual-binary-service-pin
                 stories260k-fit03-a-working-core-before-the-final-score-instruction-drives-the-sampler-score-write-low
                 (:instance s03-the-measured-core-busy-clear-and-reset-aliases-follow-the-service-contacts
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths '("rst_n" "clear" "core_busy" "score_write"))
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-head-contact s03-measured-paths car-cons cdr-cons cons-equal
                                          (:e svar) (:e s03-known-measured-paths-p) (:e bitp) (:e equal))
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))))

(local (defthmd s03-the-configured-source-edge-and-instrumented-sampler-see-the-same-physical-sample
  (equal (mv-nth 1 (s03-configured-source-edge prior pins common))
         (mv-nth 1 (s03-source-edge (s03-source-edge-environment prior pins common))))
  :hints (("Goal" :in-theory (union-theories '(s03-configured-source-edge) (theory 'minimal-theory))))))

(defthm stories260k-fit03-a-released-pre-head-clock-keeps-the-physical-sampler-idle-and-preserves-its-generator
  (b* (((mv next & &) (s03-configured-source-edge prior pins common))
       ((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (saved (s03-service-sampler-state prior)))
    (implies (and (equal (s03-pre-head-saved-cursor prior) (list 1 0 pc age i j k ell pos limit))
                  (natp pc) (< pc 99) (equal (car pins) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (s03-typed-sampler-registers-p saved) (equal (car saved) 0))
      (equal (s03-service-sampler-state next) saved)))
  :hints (("Goal"
           :use (s03-an-uncancelled-pre-head-core-clock-measures-release-core-busy-and-no-score-write
                 s03-the-configured-source-edge-and-instrumented-sampler-see-the-same-physical-sample
                 stories260k-fit03-a-released-physical-idle-sampler-with-both-writes-disabled-preserves-all-its-saved-words
                 (:instance stories260k-fit03-a-measured-busy-core-disables-the-physical-sampler-seed-write
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-measured-paths car-cons cdr-cons cons-equal (:e svar))
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))
  :rule-classes nil)
