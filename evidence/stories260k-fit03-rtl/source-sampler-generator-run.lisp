(in-package "SV")
(include-book "source-sampler-timing-run"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-seed-lifecycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defund s03-local-sampler-generator (saved)
  (list (nth 11 saved) (nth 12 saved) (nth 13 saved) (nth 14 saved)))

(defconst *s03-local-generator-next-equations*
  (s03-local-sampler-generator *s03-sampler-source-local-next*))

(local (defthmd s03-the-nth-local-sampler-expression-evaluates-to-the-nth-result
  (implies (and (natp index) (< index (len expressions)))
    (equal (svex-eval (nth index expressions) env)
           (nth index (svexlist-eval expressions env))))
  :hints (("Goal" :induct (nth index expressions)
           :in-theory (enable svexlist-eval)))))

(defthmd s03-four-generator-projections-commute-with-the-local-sampler-evaluation
  (implies (< 14 (len expressions))
    (equal (s03-local-sampler-generator (svexlist-eval expressions env))
           (svexlist-eval (s03-local-sampler-generator expressions) env)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-local-sampler-generator
                                        s03-the-nth-local-sampler-expression-evaluates-to-the-nth-result
                                        svexlist-eval-of-cons svexlist-eval-nil (:e natp))
                                      (theory 'minimal-theory)))))

(local (defthmd s03-live-generator-equations-use-only-the-clock-controls-phase-row-and-old-words
  (svex-envs-agree (svexlist-vars *s03-local-generator-next-equations*)
    (s03-live-local-clock-environment saved 0 0 0 acl2::*s03-packed-sampling-image*)
    (s03-seed-rising-env 1 0 0 0 (car saved) (cadr saved) (s03-local-sampler-generator saved)))
  :hints (("Goal"
           :in-theory (enable s03-live-local-clock-environment s03-local-sampler-clock-environment
                              svex-envs-agree svex-env-lookup svex-env-fix s14-old-pin nth
                              s03-seed-rising-env s03-local-sampler-generator)))))

(local (fgl::def-fgl-thm s03-the-isolated-sampler-generator-cut-holds-or-advances-on-the-terminal-row
  (implies (and (unsigned-byte-p 4 phase) (unsigned-byte-p 9 row)
                (unsigned-byte-p 64 seed-lo) (unsigned-byte-p 64 seed-hi)
                (unsigned-byte-p 64 state-lo) (unsigned-byte-p 64 state-hi))
    (let ((configured (list seed-lo seed-hi)) (running (list state-lo state-hi)))
      (equal (svexlist-eval *s03-local-generator-next-equations*
                           (s03-seed-rising-env 1 0 0 0 phase row (append configured running)))
             (s03-reference-seed-clock 1 0 0 0 phase row configured running))))
  :rule-classes nil))

(defund s03-local-sampler-generator-defined-p (saved)
  (and (unsigned-byte-p 64 (nth 11 saved)) (unsigned-byte-p 64 (nth 12 saved))
       (unsigned-byte-p 64 (nth 13 saved)) (unsigned-byte-p 64 (nth 14 saved))))

(local (defthmd s03-a-single-live-clock-updates-the-generator-by-the-saved-phase-and-row
  (implies (and (s03-sampled-numeric-timing-cut-ready-p saved)
                (s03-local-sampler-generator-defined-p saved))
    (equal (s03-local-sampler-generator (s03-live-sampler-edge saved))
           (s03-reference-seed-clock 1 0 0 0 (car saved) (cadr saved)
                                     (list (nth 11 saved) (nth 12 saved))
                                     (list (nth 13 saved) (nth 14 saved)))))
  :hints (("Goal"
           :use (s03-live-generator-equations-use-only-the-clock-controls-phase-row-and-old-words
                 (:instance s03-four-generator-projections-commute-with-the-local-sampler-evaluation
                            (expressions *s03-sampler-source-local-next*)
                            (env (s03-live-local-clock-environment saved 0 0 0 acl2::*s03-packed-sampling-image*)))
                 (:instance svexlist-eval-when-envs-agree
                            (x *s03-local-generator-next-equations*)
                            (env1 (s03-live-local-clock-environment saved 0 0 0 acl2::*s03-packed-sampling-image*))
                            (env2 (s03-seed-rising-env 1 0 0 0 (car saved) (cadr saved) (s03-local-sampler-generator saved))))
                 (:instance s03-the-isolated-sampler-generator-cut-holds-or-advances-on-the-terminal-row
                            (phase (car saved)) (row (cadr saved))
                            (seed-lo (nth 11 saved)) (seed-hi (nth 12 saved))
                            (state-lo (nth 13 saved)) (state-hi (nth 14 saved))))
           :in-theory (e/d (s03-live-sampler-edge s03-sampler-local-clock s03-local-sampler-clock-environment
                            s03-live-local-clock-environment s03-local-sampler-generator-defined-p
                            s03-local-sampler-generator s03-sampled-numeric-timing-cut-ready-p s03-live-sampler-phase-p)
                           (svexlist-eval svex-eval svex-env-fix svex-env-lookup nth unsigned-byte-p
                            s03-reference-seed-clock s03-typed-sampler-registers-p))))))

(local (defthmd s03-the-live-sampler-terminal-row-is-exactly-one-clock-before-completion
  (implies (s03-sampled-numeric-timing-cut-ready-p saved)
    (and (posp (s03-saved-local-sampler-clock-budget saved))
         (equal (equal (s03-saved-local-sampler-clock-budget saved) 1)
                (and (equal (car saved) 9) (equal (cadr saved) 511)))))
  :hints (("Goal" :in-theory (enable s03-sampled-numeric-timing-cut-ready-p s03-live-sampler-phase-p
                                     s03-saved-local-sampler-clock-budget s03-sampler-clocks-left
                                     unsigned-byte-p integer-range-p)))))

(defthm stories260k-fit03-the-isolated-active-sampler-preserves-its-generator-until-the-last-clock
  (let ((budget (s03-saved-local-sampler-clock-budget saved)))
    (implies (and (s03-sampled-numeric-timing-cut-ready-p saved)
                  (s03-local-sampler-generator-defined-p saved)
                  (natp clocks) (<= clocks budget))
      (equal (s03-local-sampler-generator (s03-run-uninterrupted-sampler clocks saved))
             (if (equal clocks budget)
                 (append (list (nth 11 saved) (nth 12 saved)) (acl2::ts-advance (list (nth 13 saved) (nth 14 saved))))
               (s03-local-sampler-generator saved)))))
  :hints (("Goal" :induct (s03-run-uninterrupted-sampler clocks saved)
           :in-theory (disable s03-sampled-numeric-timing-cut-ready-p s03-saved-local-sampler-clock-budget
                               s03-local-sampler-generator s03-local-sampler-generator-defined-p s03-live-sampler-edge
                               acl2::ts-advance))
          ("Subgoal *1/1" :use (s03-the-live-sampler-terminal-row-is-exactly-one-clock-before-completion))
          ("Subgoal *1/2"
           :use (s03-a-single-live-clock-updates-the-generator-by-the-saved-phase-and-row
                 s03-the-live-sampler-terminal-row-is-exactly-one-clock-before-completion
                 (:instance stories260k-fit03-the-actual-isolated-sampler-budget-counts-every-released-active-edge
                            (clocks 1)))
           :in-theory (e/d (s03-local-sampler-generator s03-local-sampler-generator-defined-p s03-reference-seed-clock)
                           (s03-sampled-numeric-timing-cut-ready-p s03-saved-local-sampler-clock-budget s03-live-sampler-edge
                            acl2::ts-advance nth))))
  :rule-classes nil)
