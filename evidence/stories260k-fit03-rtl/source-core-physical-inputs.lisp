(in-package "SV")
(include-book "source-core-physical-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-core-saved-word-binding (sampled)
  (svex-alist-extract (s03-standalone-core-state-keys) (nth 4 (s03-closed-core-overlay sampled))))

(defund s03-core-fixed-memory-binding (sampled)
  (svex-alist-extract (s03-standalone-core-fixed-memory-keys) (nth 4 (s03-closed-core-overlay sampled))))

(local (defthmd s03-the-physical-current-core-state-projection-is-the-standalone-saved-word-binding
  (and (svarlist-p (s03-standalone-core-state-keys))
       (equal (len (s03-standalone-core-state-keys)) (len (nth 5 (s03-closed-core-overlay sampled))))
       (equal (s03-core-saved-word-binding sampled)
              (pairlis$ (s03-standalone-core-state-keys) (nth 5 (s03-closed-core-overlay sampled)))))
  :hints (("Goal" :cases (sampled)
           :in-theory (union-theories '((:e s03-core-saved-word-binding)
                                        s03-core-saved-word-binding s03-closed-core-overlay (:e s03-standalone-core-state-keys)
                                        (:e len) (:e nth) (:e svarlist-p) (:e pairlis$) (:e svex-alist-extract))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-bound-standalone-saved-state-is-the-physical-service-core-state
  (equal (svex-env-extract (s03-standalone-core-state-keys)
                          (s03-standalone-core-entering-environment sampled high))
         (pairlis$ (s03-standalone-core-state-keys) (s03-closed-core-states-for-variant sampled high)))
  :hints (("Goal"
           :use (s03-the-physical-current-core-state-projection-is-the-standalone-saved-word-binding
                 (:instance svex-alist-eval-of-svex-alist-extract
                            (keys (s03-standalone-core-state-keys)) (alist (nth 4 (s03-closed-core-overlay sampled)))
                            (env high))
                 (:instance svex-alist-eval-of-pairlis$
                            (keys (s03-standalone-core-state-keys)) (vals (nth 5 (s03-closed-core-overlay sampled)))
                            (env high)))
           :in-theory (union-theories '(s03-standalone-core-entering-environment
                                        s03-closed-core-states-for-variant s03-core-saved-word-binding)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-fit03-the-bound-fixed-memory-inputs-have-identical-parent-expressions-in-both-services
  (equal (s03-core-fixed-memory-binding t) (s03-core-fixed-memory-binding nil))
  :hints (("Goal" :in-theory (union-theories '((:e s03-core-fixed-memory-binding))
                                            (theory 'minimal-theory))))
  :rule-classes nil)

(local (defthmd s03-equal-extracted-core-input-lists-imply-environment-agreement
  (implies (equal (svex-env-extract keys a) (svex-env-extract keys b))
    (svex-envs-agree keys a b))
  :hints (("Goal"
           :use ((:instance svex-env-lookup-of-svex-env-extract
                            (v (svex-envs-disagree-witness keys a b)) (vars keys) (env a))
                 (:instance svex-env-lookup-of-svex-env-extract
                            (v (svex-envs-disagree-witness keys a b)) (vars keys) (env b)))
           :in-theory (union-theories '(svex-envs-agree-by-witness) (theory 'minimal-theory))))))

(defthmd s03-matching-physical-saved-state-words-imply-the-standalone-saved-input-agreement
  (implies (equal (s03-closed-core-states-for-variant t sampled-high)
                  (s03-closed-core-states-for-variant nil greedy-high))
    (svex-envs-agree (s03-standalone-core-state-keys)
                    (s03-standalone-core-entering-environment t sampled-high)
                    (s03-standalone-core-entering-environment nil greedy-high)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-bound-standalone-saved-state-is-the-physical-service-core-state
                            (sampled t) (high sampled-high))
                 (:instance stories260k-fit03-the-bound-standalone-saved-state-is-the-physical-service-core-state
                            (sampled nil) (high greedy-high))
                 (:instance s03-equal-extracted-core-input-lists-imply-environment-agreement
                            (keys (s03-standalone-core-state-keys))
                            (a (s03-standalone-core-entering-environment t sampled-high))
                            (b (s03-standalone-core-entering-environment nil greedy-high))))
           :in-theory (theory 'minimal-theory))))

(defthm stories260k-fit03-fixed-core-memory-bindings-depend-only-on-common-configuration-keys
  (subsetp-equal (svarlist-fix (svex-alist-vars (s03-core-fixed-memory-binding t)))
                 (svarlist-fix *s03-common-config-keys*))
  :hints (("Goal" :in-theory (union-theories '((:e s03-core-fixed-memory-binding) (:e svex-alist-vars)
                                              (:e svarlist-fix) (:e subsetp-equal))
                                            (theory 'minimal-theory))))
  :rule-classes nil)

(defthmd s03-matching-common-configuration-words-imply-the-bound-fixed-memory-agreement
  (implies (equal (svex-env-extract *s03-common-config-keys* sampled-high)
                  (svex-env-extract *s03-common-config-keys* greedy-high))
    (svex-envs-agree (s03-standalone-core-fixed-memory-keys)
                    (s03-standalone-core-entering-environment t sampled-high)
                    (s03-standalone-core-entering-environment nil greedy-high)))
  :hints (("Goal"
           :use (stories260k-fit03-the-bound-fixed-memory-inputs-have-identical-parent-expressions-in-both-services
                 stories260k-fit03-fixed-core-memory-bindings-depend-only-on-common-configuration-keys
                 (:instance s03-equal-extracted-core-input-lists-imply-environment-agreement
                            (keys *s03-common-config-keys*) (a sampled-high) (b greedy-high))
                 (:instance svex-envs-agree-when-subset
                            (vars *s03-common-config-keys*) (vars2 (svex-alist-vars (s03-core-fixed-memory-binding t)))
                            (x sampled-high) (y greedy-high))
                 (:instance svex-alist-eval-when-envs-agree
                            (x (s03-core-fixed-memory-binding t)) (env1 sampled-high) (env2 greedy-high))
                 (:instance svex-alist-eval-of-svex-alist-extract
                            (keys (s03-standalone-core-fixed-memory-keys)) (alist (nth 4 (s03-closed-core-overlay t)))
                            (env sampled-high))
                 (:instance svex-alist-eval-of-svex-alist-extract
                            (keys (s03-standalone-core-fixed-memory-keys)) (alist (nth 4 (s03-closed-core-overlay nil)))
                            (env greedy-high))
                 (:instance s03-equal-extracted-core-input-lists-imply-environment-agreement
                            (keys (s03-standalone-core-fixed-memory-keys))
                            (a (s03-standalone-core-entering-environment t sampled-high))
                            (b (s03-standalone-core-entering-environment nil greedy-high))))
           :in-theory (union-theories '(s03-standalone-core-entering-environment s03-core-fixed-memory-binding)
                                      (theory 'minimal-theory)))))

(defthm stories260k-fit03-matching-physical-registers-live-ports-and-configuration-give-the-same-pre-head-core-step
  (b* ((old (s03-standalone-core-entering-environment t sampled-high))
       (pc (svex-env-lookup *s03-old-core-pc-key* old)))
    (implies (and (natp pc) (< pc 99)
                  (equal (s03-closed-core-states-for-variant t sampled-high)
                         (s03-closed-core-states-for-variant nil greedy-high))
                  (equal (svex-env-extract *s03-common-config-keys* sampled-high)
                         (svex-env-extract *s03-common-config-keys* greedy-high))
                  (svex-envs-agree *s03-standalone-core-live-input-keys* old
                                  (s03-standalone-core-entering-environment nil greedy-high)))
      (equal (s03-closed-core-states-for-variant t (svex-alist-eval (s03-closed-core-transition t) sampled-high))
             (s03-closed-core-states-for-variant nil (svex-alist-eval (s03-closed-core-transition nil) greedy-high)))))
  :hints (("Goal" :use (s03-matching-physical-saved-state-words-imply-the-standalone-saved-input-agreement
                        s03-matching-common-configuration-words-imply-the-bound-fixed-memory-agreement
                        stories260k-fit03-both-physical-service-cores-take-the-same-pre-head-step-when-their-bound-core-inputs-match)
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
