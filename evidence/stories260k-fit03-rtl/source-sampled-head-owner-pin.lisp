(in-package "SV")
(include-book "source-sampled-service-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-score-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-score-order"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-active-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-idle-phase-compiles-the-done-contact-to-zero
  (equal (s260-specialize-expressions (list (car *s03-done-equations*)) (list (s14-old-pin "phase" 0)))
         '(0))
  :hints (("Goal" :in-theory (union-theories '((:e s14-old-pin) (:e s260-specialize-expressions))
                                            (theory 'minimal-theory))))))

(local (defthmd s03-the-phase-zero-probe-vector-binds-the-completion-cut-to-idle
  (s260-binding-agrees-p (list (s14-old-pin "phase" 0))
    (pairlis$ *s03-sampler-done-cut-keys* (list rst clear 0 row)))
  :hints (("Goal" :in-theory (enable s14-old-pin s260-binding-agrees-p ACL2::pairlis$
                                     svex-env-lookup-of-cons-split)))))

(local (defthmd s03-the-done-cut-phase-row-projection-is-the-saved-pair
  (equal (take 2 saved) (list (car saved) (cadr saved)))
  :hints (("Goal" :in-theory (enable take)))))

(defthmd s03-the-source-sampler-with-saved-phase-zero-has-no-completion-strobe
  (let ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
    (implies (equal (car (s03-service-sampler-state prior)) 0)
      (equal (s260-pin "done" pre) 0)))
  :hints (("Goal"
           :use (s03-the-measured-phase-and-row-read-the-first-two-saved-sampler-words
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (env (s03-source-edge-environment prior pins common))
                            (locals *s03-sampler-done-cut-keys*) (inputs *s03-sampler-pre-source-paths*)
                            (outputs '("done" "sample_busy")) (expressions *s03-done-equations*))
                 (:instance s260-specialized-expressions-denote
                            (xs (list (car *s03-done-equations*))) (bindings (list (s14-old-pin "phase" 0)))
                            (env (pairlis$ *s03-sampler-done-cut-keys*
                                          (s03-measured-paths *s03-sampler-pre-source-paths*
                                            (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))))
           :in-theory (union-theories '(s03-the-phase-zero-probe-vector-binds-the-completion-cut-to-idle
                                        s03-the-idle-phase-compiles-the-done-contact-to-zero
                                        s03-the-done-cut-phase-row-projection-is-the-saved-pair s03-measured-paths s260-pin
                                        (:e s03-pre-probe-cut-p) svexlist-eval-of-cons svexlist-eval-nil svex-eval-of-quoted
                                        (:e svar) (:e svex-kind) (:e svex-quote->val) (:e endp) (:e zp) (:e binary-+)
                                        car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd stories260k-fit03-a-released-physical-head-clock-keeps-the-observer-request-owner
  (b* (((mv & pre &) (s03-trained-work-edge prior pins))
       ((mv & & observer-next) (s03-observe-sampled-source-edge prior pins edge ghost)))
    (implies (and (s03-head-live-cursor-p (s03-head-saved-cursor prior))
                  (s03-head-reset-released-and-not-cancelled-p pre)
                  (equal (car (s03-service-sampler-state prior)) 0))
      (equal (car observer-next) (car ghost))))
  :hints (("Goal"
           :use ((:instance s03-the-source-sampler-with-saved-phase-zero-has-no-completion-strobe
                            (common (s260-source-configuration)))
                 (:instance stories260k-fit03-observed-head-cursor-reads-the-saved-state-before-and-after-the-edge
                            (common (s260-source-configuration)))
                 (:instance s03-the-measured-core-busy-clear-and-reset-aliases-follow-the-service-contacts
                            (env (s03-source-edge-environment prior pins (s260-source-configuration)))))
           :in-theory (union-theories '(s03-head-live-cursor-p s03-head-reset-released-and-not-cancelled-p
                                        s03-observe-sampled-source-edge s03-sampled-observer-next-ownership
                                        s03-trained-work-edge s03-measured-paths s03-head-contact s260-pin
                                        mv-nth car-cons cdr-cons cons-equal (:e endp) (:e svar) (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
