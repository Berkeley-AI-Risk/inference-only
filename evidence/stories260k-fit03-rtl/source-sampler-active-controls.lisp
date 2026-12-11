(in-package "SV")
(include-book "source-sampler-timing-run"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-parked-during-sampling"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-saved-contact-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *s03-sampler-phase-row-paths* '(("sampler" . "phase") ("sampler" . "row")))
(defconst *s03-sampler-done-cut-keys* (append '("rst_n" "clear") (s03-delay-keys '("phase" "row"))))

(local (defthmd s03-sampler-phase-and-row-are-checked-saved-probes
  (and (s03-contact-saved-state-check-p *s03-sampler-phase-row-paths*)
       (equal (s03-work-low-equations *s03-sampler-phase-row-paths*)
              (take 2 *s03-source-sampler-state-expressions*))
       (s03-pre-probe-cut-p *s03-sampler-done-cut-keys* *s03-sampler-pre-source-paths*
                            '("done" "sample_busy") *s03-done-equations*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-contact-saved-state-check-p) (:e s03-work-low-equations)
                                       (:e equal) (:e take) (:e s03-pre-probe-cut-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-evaluating-the-phase-and-row-expressions-reads-the-first-two-sampler-words
  (equal (svexlist-eval (take 2 *s03-source-sampler-state-expressions*) prior)
         (take 2 (s03-service-sampler-state prior)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-service-sampler-state svexlist-eval-of-cons svexlist-eval-nil
                                       take (:e zp) (:e binary-+) car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(defthmd s03-the-measured-phase-and-row-read-the-first-two-saved-sampler-words
  (let ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
    (equal (s03-measured-paths *s03-sampler-phase-row-paths* pre)
           (take 2 (s03-service-sampler-state prior))))
  :hints (("Goal"
           :use (s03-sampler-phase-and-row-are-checked-saved-probes
                 s03-evaluating-the-phase-and-row-expressions-reads-the-first-two-sampler-words
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-sampler-phase-row-paths*)))
           :in-theory (theory 'minimal-theory))))

(local (defthmd s03-active-busy-cut-contains-only-the-saved-phase
  (equal (svexlist-vars (list (cadr *s03-done-equations*))) (s03-delay-keys '("phase")))
  :hints (("Goal" :in-theory (union-theories '((:e svexlist-vars) (:e s03-delay-keys) (:e equal))
                                           (theory 'minimal-theory))))))

(local (fgl::def-fgl-thm s03-the-compiled-busy-cut-is-active-for-every-defined-nonzero-phase
  (implies (unsigned-byte-p 4 phase)
    (equal (svex-eval (cadr *s03-done-equations*) (list (s14-old-pin "phase" phase)))
           (if (equal phase 0) 0 1)))
  :rule-classes nil))

(local (defthmd s03-busy-evaluation-can-ignore-other-done-inputs
  (equal (svex-eval (cadr *s03-done-equations*)
           (pairlis$ *s03-sampler-done-cut-keys* (list rst clear phase row)))
         (svex-eval (cadr *s03-done-equations*) (list (s14-old-pin "phase" phase))))
  :hints (("Goal"
           :use (s03-active-busy-cut-contains-only-the-saved-phase
                 (:instance svexlist-eval-when-envs-agree
                            (x (list (cadr *s03-done-equations*)))
                            (env1 (pairlis$ *s03-sampler-done-cut-keys* (list rst clear phase row)))
                            (env2 (list (s14-old-pin "phase" phase)))))
           :in-theory (enable s03-delay-keys s14-old-pin svex-envs-agree svex-env-lookup svex-env-fix)))))

(local (defthmd s03-the-first-two-sampler-words-are-the-phase-row-pair
  (equal (take 2 saved) (list (car saved) (cadr saved)))
  :hints (("Goal" :in-theory (enable take)))))

(defthm stories260k-fit03-measured-sampler-busy-is-the-nonzero-saved-phase
  (let* ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
         (phase (car (s03-service-sampler-state prior))))
    (implies (unsigned-byte-p 4 phase)
      (equal (svex-env-lookup "sample_busy" pre) (if (equal phase 0) 0 1))))
  :hints (("Goal"
           :use (s03-sampler-phase-and-row-are-checked-saved-probes
                 s03-the-measured-phase-and-row-read-the-first-two-saved-sampler-words
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (env (s03-source-edge-environment prior pins common))
                            (locals *s03-sampler-done-cut-keys*) (inputs *s03-sampler-pre-source-paths*)
                            (outputs '("done" "sample_busy")) (expressions *s03-done-equations*))
                 (:instance s03-busy-evaluation-can-ignore-other-done-inputs
                            (rst (svex-env-lookup "rst_n" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (clear (svex-env-lookup "clear" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (phase (car (s03-service-sampler-state prior)))
                            (row (cadr (s03-service-sampler-state prior))))
                 (:instance s03-the-compiled-busy-cut-is-active-for-every-defined-nonzero-phase
                            (phase (car (s03-service-sampler-state prior)))))
           :in-theory (union-theories '(s03-measured-paths (:e svar) s03-the-first-two-sampler-words-are-the-phase-row-pair
                                      svexlist-eval-of-cons svexlist-eval-nil
                                      car-cons cdr-cons cons-equal (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
