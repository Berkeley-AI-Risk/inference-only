(in-package "SV")
(include-book "source-sampler-parked-tape-read"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-physical-terminal"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-physical-head-cursor-starts-with-the-measured-core-busy-bit
  (equal (car (s03-measured-paths *s03-head-cursor-paths* pre))
         (s03-head-contact "busy" pre))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s03-head-contact
                                        car-cons cdr-cons (:e svar) (:e endp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd stories260k-fit03-an-actual-prepared-sampling-prefix-disables-tape-reads-at-its-next-clock
  (b* ((common (s260-source-configuration))
       (boundary (s03-service-state-after-pins prefix prior common))
       (env (s03-source-edge-environment boundary pin common))
       ((mv & pre &) (s03-work-edge env)))
    (implies (and (s03-local-sampling-entry-p scores (s03-service-sampler-state prior))
                  (equal (car (s03-head-saved-cursor prior)) 0)
                  (s03-released-uncleared-sampling-pin-prefix-p prefix prior common)
                  (<= (len prefix) 3137))
      (equal (svex-env-lookup "re" (s03-measured-tape-primitive-inputs pre)) 0)))
  :hints (("Goal"
           :use ((:instance s03-a-prepared-source-sampler-prefix-establishes-an-active-run-with-a-3138-clock-budget
                            (pins prefix) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-observed-head-cursor-reads-the-saved-state-before-and-after-the-edge
                            (prior (s03-service-state-after-pins prefix prior (s260-source-configuration)))
                            (pins pin) (common (s260-source-configuration)))
                 (:instance s03-the-physical-head-cursor-starts-with-the-measured-core-busy-bit
                            (pre (mv-nth 1 (s03-trained-work-edge
                              (s03-service-state-after-pins prefix prior (s260-source-configuration)) pin))))
                 (:instance stories260k-fit03-a-parked-core-disables-the-actual-tape-read-port-even-at-sampler-completion
                            (env (s03-source-edge-environment
                              (s03-service-state-after-pins prefix prior (s260-source-configuration))
                              pin (s260-source-configuration)))))
           :in-theory (union-theories '(s03-trained-work-edge)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
