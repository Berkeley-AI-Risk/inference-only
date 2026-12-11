(in-package "SV")
(include-book "source-tape-core-busy"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-active-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-service-core-busy-wire-is-the-actual-core-output-connection
  (s03-pre-probe-cut-p '("busy") '(("core" . "busy")) '("core_busy") '("busy"))
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (defthmd s03-the-core-busy-wire-and-cursor-busy-probe-have-the-same-four-state-value
  (equal (svexlist-eval '("busy") (pairlis$ '("busy") (s03-measured-paths '(("core" . "busy")) pre)))
         (s03-measured-paths '(("core" . "busy")) pre))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths pairlis$ svexlist-eval svex-eval svex-kind svex-var->name
                            svex-env-lookup-of-cons-split 4vec-p-of-svex-env-lookup 4vec-fix-of-4vec)
                           (svex-env-lookup))))))

(local (defthmd s03-the-physical-core-busy-signal-is-the-saved-cursor-busy-bit
  (let ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
    (equal (svex-env-lookup "core_busy" pre) (car (s03-pre-head-saved-cursor prior))))
  :hints (("Goal"
           :use (s03-the-service-core-busy-wire-is-the-actual-core-output-connection
                 s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals '("busy")) (inputs '(("core" . "busy")))
                            (outputs '("core_busy")) (expressions '("busy"))
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-core-busy-wire-and-cursor-busy-probe-have-the-same-four-state-value
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (union-theories '(s03-measured-paths car-cons cdr-cons cons-equal (:e svar))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-an-idle-sampler-phase-specializes-the-completion-expression-to-zero
  (equal (s260-specialize-expressions (list (car *s03-done-equations*)) (list (s14-old-pin "phase" 0)))
         '(0))
  :hints (("Goal" :in-theory (union-theories '((:e s14-old-pin) (:e s260-specialize-expressions))
                                           (theory 'minimal-theory))))))

(local (defthmd s03-a-sampler-done-cut-with-phase-zero-binds-the-actual-idle-word
  (s260-binding-agrees-p (list (s14-old-pin "phase" 0))
    (pairlis$ *s03-sampler-done-cut-keys* (list rst clear 0 row)))
  :hints (("Goal" :in-theory (enable s14-old-pin s260-binding-agrees-p ACL2::pairlis$
                                     svex-env-lookup-of-cons-split)))))

(local (defthmd s03-two-sampler-projections-select-the-first-two-saved-words
  (equal (take 2 words) (list (car words) (cadr words)))
  :hints (("Goal" :in-theory (enable take)))))

(local (defthmd s03-sampler-completion-is-low-at-saved-phase-zero
  (let ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
    (implies (equal (car (s03-service-sampler-state prior)) 0)
      (equal (svex-env-lookup "done" pre) 0)))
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
           :in-theory (union-theories '(s03-a-sampler-done-cut-with-phase-zero-binds-the-actual-idle-word
                                        s03-an-idle-sampler-phase-specializes-the-completion-expression-to-zero
                                        s03-measured-paths s03-two-sampler-projections-select-the-first-two-saved-words
                                        (:e s03-pre-probe-cut-p) svexlist-eval-of-cons svexlist-eval-nil svex-eval-of-quoted
                                        (:e svar) (:e svex-kind) (:e svex-quote->val) (:e zp) (:e binary-+) car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-the-busy-core-with-an-idle-sampler-physically-disables-the-tape-write-port
  (let ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
    (implies (and (equal (car (s03-pre-head-saved-cursor prior)) 1)
                  (equal (car (s03-service-sampler-state prior)) 0))
      (equal (svex-env-lookup "we" (s03-measured-tape-primitive-inputs pre)) 0)))
  :hints (("Goal"
           :use (s03-the-physical-core-busy-signal-is-the-saved-cursor-busy-bit
                 s03-sampler-completion-is-low-at-saved-phase-zero
                 (:instance stories260k-fit03-a-measured-busy-core-without-sampler-completion-blocks-append-and-the-tape-write
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (e/d (s03-measured-tape-primitive-inputs s03-measured-paths
                            pairlis$ svex-env-lookup-of-cons-split)
                           (svex-env-lookup s03-work-edge s03-source-edge-environment mv-nth))
           :do-not-induct t))
  :rule-classes nil)
