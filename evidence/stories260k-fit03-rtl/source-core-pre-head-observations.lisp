(in-package "SV")
(include-book "source-core-shared-observations"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/sets" :dir :system))

(defund s03-the-two-core-work-observers-agree-at-pre-head-pc (pc)
  (s03-check-normalized-closed-core-overlay
    (s03-source-controller-at-pc (s03-standalone-core-work-probes t) pc)
    (s03-source-controller-at-pc (s03-standalone-core-work-probes nil) pc)))

(defun s03-the-two-core-work-observers-agree-below-pc (limit)
  (if (zp limit) t
    (and (s03-the-two-core-work-observers-agree-at-pre-head-pc (1- limit))
         (s03-the-two-core-work-observers-agree-below-pc (1- limit)))))

(local (defthmd s03-all-pre-head-observed-core-coordinate-specializations-match
  (s03-the-two-core-work-observers-agree-below-pc 99)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-the-two-core-work-observers-agree-below-pc))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-entering-pre-head-pc-selects-a-checked-observer-specialization
  (implies (and (natp pc) (natp limit) (< pc limit) (s03-the-two-core-work-observers-agree-below-pc limit))
    (s03-the-two-core-work-observers-agree-at-pre-head-pc pc))
  :hints (("Goal"
           :induct (s03-the-two-core-work-observers-agree-below-pc limit)
           :in-theory (e/d (s03-the-two-core-work-observers-agree-below-pc)
                           (s03-the-two-core-work-observers-agree-at-pre-head-pc))))))

(local (defthmd s03-a-checked-normalized-observer-specialization-has-the-same-evaluation
  (implies (s03-check-normalized-closed-core-overlay left right)
    (equal (svexlist-eval left env) (svexlist-eval right env)))
  :hints (("Goal"
           :use ((:instance s03-composed-core-term-list-comparison-denotes-equal-four-state-values
                            (as (svexlist-rewrite-fixpoint left :count 3)) (bs (svexlist-rewrite-fixpoint right :count 3)))
                 (:instance svexlist-rewrite-fixpoint-correct (x left) (count 3) (verbosep nil))
                 (:instance svexlist-rewrite-fixpoint-correct (x right) (count 3) (verbosep nil)))
           :in-theory (union-theories '(s03-check-normalized-closed-core-overlay) (theory 'minimal-theory))))))

(local (defthmd s03-both-standalone-work-observers-return-the-same-values-under-a-common-pre-head-environment
  (let ((pc (svex-env-lookup *s03-old-core-pc-key* env)))
    (implies (and (natp pc) (< pc 99))
      (equal (svexlist-eval (s03-standalone-core-work-probes t) env)
             (svexlist-eval (s03-standalone-core-work-probes nil) env))))
  :hints (("Goal"
           :use (s03-all-pre-head-observed-core-coordinate-specializations-match
                 (:instance s03-the-entering-pre-head-pc-selects-a-checked-observer-specialization
                            (limit 99) (pc (svex-env-lookup *s03-old-core-pc-key* env)))
                 (:instance s03-a-checked-normalized-observer-specialization-has-the-same-evaluation
                            (left (s03-source-controller-at-pc (s03-standalone-core-work-probes t)
                                    (svex-env-lookup *s03-old-core-pc-key* env)))
                            (right (s03-source-controller-at-pc (s03-standalone-core-work-probes nil)
                                     (svex-env-lookup *s03-old-core-pc-key* env))))
                 (:instance s03-specializing-a-defined-delayed-pc-preserves-evaluation
                            (exprs (s03-standalone-core-work-probes t)) (pc (svex-env-lookup *s03-old-core-pc-key* env)))
                 (:instance s03-specializing-a-defined-delayed-pc-preserves-evaluation
                            (exprs (s03-standalone-core-work-probes nil)) (pc (svex-env-lookup *s03-old-core-pc-key* env))))
           :in-theory (union-theories '(s03-the-two-core-work-observers-agree-at-pre-head-pc (:e <) (:e natp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-pre-head-observations-read-only-the-saved-core-live-ports-and-fixed-config
  (subsetp-equal (svarlist-fix (svexlist-vars (s03-standalone-core-work-probes nil)))
                 (svarlist-fix (append (s03-standalone-core-state-keys)
                               (append *s03-standalone-core-live-input-keys* (s03-standalone-core-fixed-memory-keys)))))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-standalone-core-work-probes) (:e s03-standalone-core-state-keys)
                                        (:e s03-standalone-core-fixed-memory-keys) (:e svarlist-fix)
                                        (:e svexlist-vars) (:e subsetp-equal) (:e append))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-two-pre-head-source-services-expose-the-same-bound-core-work-observations
  (let* ((sampled (s03-standalone-core-entering-environment t sampled-env))
         (greedy (s03-standalone-core-entering-environment nil greedy-env))
         (pc (svex-env-lookup *s03-old-core-pc-key* sampled)))
    (implies (and (natp pc) (< pc 99)
                  (equal (s03-closed-core-states-for-variant t sampled-env) (s03-closed-core-states-for-variant nil greedy-env))
                  (equal (svex-env-extract *s03-common-config-keys* sampled-env) (svex-env-extract *s03-common-config-keys* greedy-env))
                  (svex-envs-agree *s03-standalone-core-live-input-keys* sampled greedy))
      (equal (s03-measured-paths *s03-shared-observed-core-paths* (svex-alist-eval (s03-core-live-port-table t) sampled-env))
             (s03-measured-paths *s03-shared-observed-core-paths* (svex-alist-eval (s03-core-live-port-table nil) greedy-env)))))
  :hints (("Goal"
           :use (s03-the-pre-head-observations-read-only-the-saved-core-live-ports-and-fixed-config
                 (:instance s03-both-standalone-work-observers-return-the-same-values-under-a-common-pre-head-environment
                            (env (s03-standalone-core-entering-environment t sampled-env)))
                 (:instance stories260k-fit03-both-actual-work-observers-read-their-own-bound-standalone-core-expressions
                            (sampled t) (env sampled-env))
                 (:instance stories260k-fit03-both-actual-work-observers-read-their-own-bound-standalone-core-expressions
                            (sampled nil) (env greedy-env))
                 (:instance s03-matching-physical-saved-state-words-imply-the-standalone-saved-input-agreement
                            (sampled-high sampled-env) (greedy-high greedy-env))
                 (:instance s03-matching-common-configuration-words-imply-the-bound-fixed-memory-agreement
                            (sampled-high sampled-env) (greedy-high greedy-env))
                 (:instance svex-envs-agree-when-subset
                            (vars2 (svexlist-vars (s03-standalone-core-work-probes nil)))
                            (vars (append (s03-standalone-core-state-keys)
                                     (append *s03-standalone-core-live-input-keys* (s03-standalone-core-fixed-memory-keys))))
                            (x (s03-standalone-core-entering-environment t sampled-env))
                            (y (s03-standalone-core-entering-environment nil greedy-env)))
                 (:instance svexlist-eval-when-envs-agree
                            (x (s03-standalone-core-work-probes nil))
                            (env1 (s03-standalone-core-entering-environment t sampled-env))
                            (env2 (s03-standalone-core-entering-environment nil greedy-env))))
           :in-theory (union-theories '(svex-envs-agree-of-append booleanp) (theory 'minimal-theory))))
  :rule-classes nil)
