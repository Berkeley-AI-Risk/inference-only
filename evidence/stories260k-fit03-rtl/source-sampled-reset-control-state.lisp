(in-package "SV")
(include-book "source-pre-head-saved-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-effect-registers"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-projection" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

(defconst *s03-sampled-reset-core-cursor* '(0 0 0 0 0 0 0 0 0 0))
(local (defconst *s03-sampled-phase-path* '(("sampler" . "phase"))))
(local (defconst *s03-sampled-reset-control-paths*
  (append *s03-pre-head-saved-cursor-paths* *s03-sampled-phase-path*)))
(local (defconst *s03-sampled-reset-control-values*
  (append *s03-sampled-reset-core-cursor* '(0))))
(local (defconst *s03-sampled-reset-control-terms* (s03-work-high-equations *s03-sampled-reset-control-paths*)))

(local (defthmd s03-reset-specializes-the-actual-core-cursor-and-sampler-phase-equations-to-zero
  (and (s03-known-measured-paths-p *s03-sampled-reset-control-paths* *s03-work-probe-equations*)
       (s03-four-state-list-equal-p
        (s260-specialize-expressions *s03-sampled-reset-control-terms* '(("rst_n" . 0)))
        *s03-sampled-reset-control-values*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-known-measured-paths-p) (:e s03-four-state-list-equal-p)
                                        (:e s260-specialize-expressions))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-reset-clock-environment-has-the-asserted-reset-binding
  (implies (equal (car pins) 0)
    (s260-binding-agrees-p '(("rst_n" . 0)) (s03-source-edge-environment prior pins common)))
  :hints (("Goal"
           :in-theory (enable s260-binding-agrees-p s03-source-edge-environment acons
                              svex-env-lookup-of-cons-split)))))

(local (defthmd s03-the-first-measured-sampler-register-is-its-phase-probe
  (equal (car (s03-measured-paths *s03-sampler-register-observation-paths* post))
         (car (s03-measured-paths *s03-sampled-phase-path* post)))
  :hints (("Goal"
           :expand ((s03-measured-paths *s03-sampler-register-observation-paths* post)
                    (s03-measured-paths *s03-sampled-phase-path* post))
           :in-theory (union-theories '(car-cons (:e car) (:e endp) (:e cdr) (:e svar))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-complete-reset-control-vector-defines-the-physical-cursor-and-phase
  (implies (equal (s03-measured-paths *s03-sampled-reset-control-paths* post) *s03-sampled-reset-control-values*)
    (and (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* post) *s03-sampled-reset-core-cursor*)
         (equal (car (s03-measured-paths *s03-sampled-phase-path* post)) 0)))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths cons-equal car-cons cdr-cons) (svex-env-lookup))
           :do-not-induct t))))

(local (defthmd s03-the-reset-clock-measures-zero-for-the-core-cursor-and-sampler-phase
  (implies (s260-binding-agrees-p '(("rst_n" . 0)) env)
    (equal (s03-measured-paths *s03-sampled-reset-control-paths* (mv-nth 2 (s03-work-edge env)))
           *s03-sampled-reset-control-values*))
  :hints (("Goal"
           :use (s03-reset-specializes-the-actual-core-cursor-and-sampler-phase-equations-to-zero
                 (:instance s03-work-high-equations-denote-the-expanded-post-probes
                            (paths *s03-sampled-reset-control-paths*))
                 (:instance s260-specialized-expressions-denote
                            (xs *s03-sampled-reset-control-terms*) (bindings '(("rst_n" . 0))))
                 (:instance s03-four-state-list-equal-denotes
                            (xs (s260-specialize-expressions *s03-sampled-reset-control-terms* '(("rst_n" . 0))))
                            (ys *s03-sampled-reset-control-values*)))
           :in-theory (union-theories '(svexlist-eval-of-cons svexlist-eval-nil svex-eval-of-quoted
                                        (:e s03-work-high-equations) (:e svex-kind) (:e svex-quote->val))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthm stories260k-fit03-the-first-effective-reset-parks-the-actual-core-and-sampler-control-state
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next & &) (s03-work-edge env)))
    (implies (equal (car pins) 0)
      (and (equal (s03-pre-head-saved-cursor next) *s03-sampled-reset-core-cursor*)
           (equal (car (s03-service-sampler-state next)) 0))))
  :hints (("Goal"
           :use (s03-the-reset-clock-environment-has-the-asserted-reset-binding
                 s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge
                 stories260k-fit03-the-sampler-effect-observer-reads-the-exact-saved-registers-before-and-after-the-edge
                 (:instance s03-the-reset-clock-measures-zero-for-the-core-cursor-and-sampler-phase
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-first-measured-sampler-register-is-its-phase-probe
                            (post (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-complete-reset-control-vector-defines-the-physical-cursor-and-phase
                            (post (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
