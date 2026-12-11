(in-package "SV")
(include-book "source-sampled-nonterminal-parser-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-transmitting-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parked-core-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-precommit-tape"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-active-run"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-external-core-busy-probe-checks-as-a-saved-contact
  (s03-contact-saved-state-check-p '("core_busy"))
  :hints (("Goal" :in-theory (union-theories '((:e s03-contact-saved-state-check-p))
                                            (theory 'minimal-theory))))))

(local (defthmd s03-the-saved-core-busy-at-the-work-post-edge-reads-the-next-saved-contact
  (b* (((mv next & post) (s03-work-edge (s03-source-edge-environment prior pins common)))
       ((mv & after &) (s03-work-edge (s03-source-edge-environment next pins common))))
    (equal (s260-pin "core_busy" post) (s260-pin "core_busy" after)))
  :hints (("Goal"
           :use (s03-the-external-core-busy-probe-checks-as-a-saved-contact
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths '("core_busy")))
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths '("core_busy"))
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (union-theories '(s03-measured-paths s260-pin
                                        car-cons cdr-cons cons-equal (:e endp) (:e svar))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-work-sampler-vector-lists-the-actual-control-pins
  (let ((inputs (s03-measured-paths *s03-sampler-service-paths* pre)))
    (implies (and (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
                  (equal (s260-pin "seed_write" pre) 0) (equal (s260-pin "score_write" pre) 0))
      (s03-source-isolated-sampler-controls-p inputs)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-source-isolated-sampler-controls-p s03-measured-paths
                                        s260-pin nth car-cons cdr-cons (:e svar) (:e endp)
                                        (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pin ,common))
       (clock `(s03-work-edge ,env))
       (next `(mv-nth 0 ,clock))
       (pre `(mv-nth 1 ,clock))
       (post `(mv-nth 2 ,clock))
       (configured `(mv-nth 1 (s03-configured-source-edge prior pin ,common)))
       (sample '(s03-service-sampler-state prior))
       (phase `(car ,sample))
       (row `(cadr ,sample))
       (base `((equal (car pin) 1)
               (s03-physical-core-engines-are-parked-p prior)
               (equal (car (s03-head-saved-cursor prior)) 0)
               (unsigned-byte-p 4 ,phase) (not (equal ,phase 0))
               (unsigned-byte-p 9 ,row) (not (and (equal ,phase 9) (equal ,row 511)))
               (s03-release-sampling-without-clear-p ,configured)))
       (observed `((equal (s260-pin "rst_n" ,pre) 1)
                   (equal (s260-pin "clear" ,pre) 0)
                   (equal (s260-pin "done" ,pre) 0)
                   (equal (s260-pin "sample_busy" ,pre) 1)
                   (equal (s260-pin "core_busy" ,pre) 0)
                   (equal (s260-pin "score_write" ,pre) 0)
                   (equal (s260-pin "seed_write" ,pre) 0)
                   (equal (s260-pin "start" ,pre) 0)
                   (equal (s260-pin '("tape_ram" . "CEA") ,pre) 0))))
    `(progn
       (local (defthmd s03-configured-release-and-sampler-position-give-the-work-release-pins
         (implies (and ,@base) (and ,@(take 4 observed)))
         :hints (("Goal"
                  :use ((:instance s03-the-preterminal-clock-reads-defined-sampler-controls-and-the-saved-core-busy-contact
                                   (pins pin) (common ,common))
                        (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                                   (paths '("rst_n" "clear" "done" "sample_busy")) (env ,env)))
                  :in-theory (union-theories '(s03-configured-source-edge s03-release-sampling-without-clear-p
                                               s03-measured-paths s260-pin car-cons cdr-cons cons-equal
                                               (:e equal) (:e endp) (:e svar) (:e s03-known-measured-paths-p))
                                             (theory 'minimal-theory))
                  :do-not-induct t))))
       (local (defthmd s03-a-released-parked-active-sampler-disables-the-observed-work-strobes
         (implies (and ,@base ,@(take 4 observed))
           (and ,@(nthcdr 4 observed)))
         :hints (("Goal"
                  :use ((:instance s03-a-released-source-clock-supplies-the-parked-work-bindings-from-its-saved-busy-words
                                   (pins pin) (common ,common))
                        (:instance s03-the-parked-iterative-bindings-confirm-the-measured-core-busy-contact-is-zero
                                   (env ,env))
                        (:instance stories260k-fit03-observed-head-cursor-reads-the-saved-state-before-and-after-the-edge
                                   (pins pin) (common ,common))
                        (:instance stories260k-fit03-active-sampler-and-idle-core-disable-restart-and-both-sampler-writes
                                   (pins pin) (common ,common))
                        (:instance stories260k-fit03-measured-busy-sampler-disables-append-restart-and-seed-writes
                                   (env ,env))
                        (:instance stories260k-fit03-a-measured-active-sampler-without-completion-blocks-append-and-the-physical-tape-write
                                   (env ,env))
                        (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                                   (paths '("sample_busy" "append_ok" "start" "seed_write")) (env ,env)))
                  :in-theory (union-theories '(s03-measured-paths s03-head-contact s260-pin
                                               car-cons cdr-cons cons-equal (:e endp) (:e svar)
                                               (:e equal) (:e s03-known-measured-paths-p))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-defined-released-preterminal-sampler-has-only-sampler-work-and-keeps-the-core-engines-parked
         (implies (and ,@base)
           (and ,@observed
                (s260-binding-agrees-p *s03-parked-issue-busy-bindings* ,env)
                (s03-physical-core-engines-are-parked-p ,next)
                (equal (s260-pin "core_busy" ,post) 0)
                (s03-source-isolated-sampler-controls-p
                  (s03-measured-paths *s03-sampler-service-paths* ,pre))))
         :hints (("Goal"
                  :use (s03-configured-release-and-sampler-position-give-the-work-release-pins
                        s03-a-released-parked-active-sampler-disables-the-observed-work-strobes
                        (:instance s03-a-released-source-clock-supplies-the-parked-work-bindings-from-its-saved-busy-words
                                   (pins pin) (common ,common))
                        (:instance stories260k-fit03-a-released-clock-without-a-start-keeps-the-three-actual-core-engines-parked
                                   (pins pin) (common ,common))
                        (:instance s03-a-released-source-clock-supplies-the-parked-work-bindings-from-its-saved-busy-words
                                   (prior ,next) (pins pin) (common ,common))
                        (:instance s03-the-parked-iterative-bindings-confirm-the-measured-core-busy-contact-is-zero
                                   (env (s03-source-edge-environment ,next pin ,common)))
                        (:instance s03-the-work-sampler-vector-lists-the-actual-control-pins (pre ,pre))
                        (:instance s03-the-saved-core-busy-at-the-work-post-edge-reads-the-next-saved-contact
                                   (pins pin) (common ,common)))
                  :in-theory (theory 'minimal-theory)
                  :do-not '(preprocess)
                  :do-not-induct t))))))
