(in-package "SV")
(include-book "source-sampled-core-service-record"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-sampler-idle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-tape-before-sampling"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-busy-command-outputs"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-running-core-cursor-and-connected-ports-read-the-service-release-condition
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre)
                         (list 1 0 pc age i j k ell pos limit))
                  (equal (s03-head-contact "rst_n" pre) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
           (equal (svex-env-lookup "core_busy" pre) 1))))
  :hints (("Goal"
           :use (s03-the-measured-core-busy-clear-and-reset-aliases-follow-the-service-contacts)
           :in-theory (union-theories '(s03-measured-paths s03-head-contact s260-pin
                                        cons-equal car-cons cdr-cons (:e svar) (:e endp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-quiet-port-proof-projects-the-saved-phase-and-row
  (equal (take 2 words) (list (car words) (cadr words)))
  :hints (("Goal" :in-theory (enable take)))))

(local (defthmd s03-the-quiet-sampler-and-tape-ports-use-the-measured-phase-and-write-enable
  (let ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
    (implies (and (equal (car (s03-service-sampler-state prior)) 0)
                  (equal (svex-env-lookup "we" (s03-measured-tape-primitive-inputs pre)) 0)
                  (equal (s03-measured-paths *s03-busy-disabled-command-paths* pre) '(0 0 0)))
      (and (equal (s260-pin '("sampler" . "phase") pre) 0)
           (equal (s260-pin '("tape_ram" . "CEA") pre) 0)
           (equal (s260-pin "seed_write" pre) 0))))
  :hints (("Goal"
           :use (s03-the-measured-phase-and-row-read-the-first-two-saved-sampler-words)
           :in-theory (union-theories '(s03-measured-tape-primitive-inputs s03-measured-paths s260-pin
                                        s03-the-quiet-port-proof-projects-the-saved-phase-and-row pairlis$
                                        svex-env-lookup-of-cons-split 4vec-fix-of-4vec 4vec-p-of-svex-env-lookup
                                        cons-equal car-cons cdr-cons (:e svar) (:e svar-fix) (:e endp)
                                        (:e equal) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-saved-released-work-cursor-has-the-busy-bit-set
  (implies (equal (s03-pre-head-saved-cursor prior) (list 1 0 pc age i j k ell pos limit))
    (equal (car (s03-pre-head-saved-cursor prior)) 1))
  :hints (("Goal" :in-theory (union-theories '(car-cons) (theory 'minimal-theory))))))

(defthmd s03-the-released-working-core-before-score-retirement-has-only-core-work-ports-enabled
  (b* ((common (s260-source-configuration))
       (env (s03-source-edge-environment prior pins common))
       ((mv & pre &) (s03-work-edge env))
       (cursor (list 1 0 pc age i j k ell pos limit)))
    (implies (and (equal (s03-pre-head-saved-cursor prior) cursor)
                  (natp pc) (< pc 99) (equal (car pins) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (equal (car (s03-service-sampler-state prior)) 0))
      (s03-released-clock-has-only-core-work-p pre)))
  :hints (("Goal"
           :use ((:instance s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge
                            (common (s260-source-configuration)))
                 (:instance stories260k-fit03-the-core-reset-contact-reads-the-actual-binary-service-pin
                            (common (s260-source-configuration)))
                 (:instance s03-the-running-core-cursor-and-connected-ports-read-the-service-release-condition
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance stories260k-fit03-either-physical-busy-contact-disables-append-step-launch-and-seed-write
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance stories260k-fit03-a-working-core-before-the-final-score-instruction-drives-the-sampler-score-write-low
                            (common (s260-source-configuration)))
                 s03-a-saved-released-work-cursor-has-the-busy-bit-set
                 (:instance stories260k-fit03-the-busy-core-with-an-idle-sampler-physically-disables-the-tape-write-port
                            (common (s260-source-configuration)))
                 (:instance s03-the-quiet-sampler-and-tape-ports-use-the-measured-phase-and-write-enable
                            (common (s260-source-configuration))))
           :in-theory (union-theories '(s03-released-clock-has-only-core-work-p s260-pin
                                        car-cons (:e svar) (:e bitp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
