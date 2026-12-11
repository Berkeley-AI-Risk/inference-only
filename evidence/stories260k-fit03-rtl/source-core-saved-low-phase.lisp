(in-package "SV")
(include-book "source-core-full-phase-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-saved-environment"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-sampled-core-delay-expressions-read-only-saved-state
  (let ((xs (nth 5 (s03-closed-core-overlay t))))
    (and (equal (svarlist-fix (svexlist-vars xs)) (svexlist-vars xs))
         (s03-core-projection-reads-only-saved-delays-p t)))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-closed-core-overlay) (:e nth) (:e svarlist-fix)
                                        (:e svexlist-vars) (:e s03-core-projection-reads-only-saved-delays-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-configured-clock-bit-is-outside-the-sampled-core-delay-reads
  (implies (not (member-equal "clk" (svarlist-fix vars)))
    (svex-envs-agree vars (acons "clk" 0 env) env))
  :hints (("Goal"
           :induct (svex-envs-agree vars env env)
           :in-theory (enable svex-envs-agree svex-env-lookup-of-cons-split svarlist-fix acons)))))

(defthm stories260k-fit03-configuring-the-low-clock-leaves-the-physical-entering-core-saved-words-unchanged
  (equal (s03-closed-core-states-for-variant t (s03-sampled-core-clock-environment nil prior pins common))
         (s03-closed-core-states-for-variant t prior))
  :hints (("Goal"
           :use (s03-the-sampled-core-delay-expressions-read-only-saved-state
                 (:instance s03-projecting-only-saved-delays-is-independent-of-the-service-pins-and-model
                            (xs (nth 5 (s03-closed-core-overlay t))))
                 (:instance s03-the-configured-clock-bit-is-outside-the-sampled-core-delay-reads
                            (vars (svexlist-vars (nth 5 (s03-closed-core-overlay t))))
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance svexlist-eval-when-envs-agree
                            (x (nth 5 (s03-closed-core-overlay t)))
                            (env1 (acons "clk" 0 (s03-source-edge-environment prior pins common)))
                            (env2 (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-closed-core-states-for-variant s03-sampled-core-clock-environment
                                        s03-saved-core-parent-variables s03-core-projection-reads-only-saved-delays-p
                                        s03-closed-core-transition (:e not) (:e consp))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
