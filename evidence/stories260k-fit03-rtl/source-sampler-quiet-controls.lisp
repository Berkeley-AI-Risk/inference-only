(in-package "SV")
(include-book "source-sample-response-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-writes-disabled-by-busy*
  (list (nth 2 *s03-packet-equations*) (nth 3 *s03-packet-equations*) (nth 4 *s03-packet-equations*)))

(defconst *s03-busy-specialized-packet-writes*
  (svexlist-rewrite-top (svexlist-compose *s03-writes-disabled-by-busy* '(("sample_busy" . 1)))))

(local (defthm s03-the-busy-packet-specialization-disables-append-start-and-seed
  (equal *s03-busy-specialized-packet-writes* '(0 0 0))
  :hints (("Goal" :in-theory (union-theories '((:e equal)) (theory 'minimal-theory))))
  :rule-classes nil))

(local (defthmd s03-evaluating-specialized-packet-expressions-keeps-the-busy-input
  (equal (svexlist-eval (svexlist-rewrite-top (svexlist-compose xs '(("sample_busy" . 1)))) env)
         (svexlist-eval xs (acons "sample_busy" 1 env)))
  :hints (("Goal"
           :in-theory (union-theories '(svexlist-rewrite-top-correct svexlist-eval-of-svexlist-compose
                                       svex-alist-eval svex-alist-eval-aux
                                       svex-eval-of-quoted car-cons cdr-cons binary-append acons
                                       (:e svar-p) (:e svex-kind) (:e svex-quote->val))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-busy-packet-write-evaluation-uses-the-known-busy-input
  (equal (svexlist-eval *s03-busy-specialized-packet-writes* env)
         (svexlist-eval *s03-writes-disabled-by-busy* (acons "sample_busy" 1 env)))
  :hints (("Goal"
           :use ((:instance s03-evaluating-specialized-packet-expressions-keeps-the-busy-input
                            (xs *s03-writes-disabled-by-busy*)))
           :in-theory (union-theories '((:e svexlist-compose) (:e svexlist-rewrite-top))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-setting-sampler-busy-to-its-measured-value-keeps-the-environment
  (implies (equal (svex-env-lookup "sample_busy" env) 1)
    (svex-envs-agree vars (acons "sample_busy" 1 env) env))
  :hints (("Goal" :in-theory (enable svex-envs-agree-by-witness svex-env-lookup svex-env-fix)))))

(local (defthmd s03-packet-output-start-and-seed-contacts-are-the-specified-positions
  (and (equal (svex-env-lookup "sample_busy"
                (pairlis$ *s03-packet-inputs* (s03-measured-paths *s03-packet-inputs* pre)))
              (svex-env-lookup "sample_busy" pre))
       (equal (take 3 (nthcdr 2 (s03-measured-paths *s03-packet-output-paths* pre)))
              (s03-measured-paths '("append_ok" "start" "seed_write") pre)))
  :hints (("Goal" :in-theory (enable s03-measured-paths svex-env-lookup svex-env-fix)))))

(local (defthmd s03-the-gated-packet-writes-are-the-corresponding-local-output-equations
  (equal (svexlist-eval *s03-writes-disabled-by-busy* env)
         (take 3 (nthcdr 2 (svexlist-eval *s03-packet-equations* env))))
  :hints (("Goal"
           :in-theory (union-theories '(svexlist-eval-of-cons svexlist-eval-nil car-cons cdr-cons
                                       take nthcdr (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-three-zero-expressions-evaluate-to-three-zero-words
  (equal (svexlist-eval '(0 0 0) env) '(0 0 0))
  :hints (("Goal" :in-theory (enable svexlist-eval svex-eval svex-kind svex-quote->val)))))

(local (defthmd s03-the-three-local-packet-writes-are-zero-when-the-sampler-is-busy
  (implies (equal (svex-env-lookup "sample_busy" env) 1)
    (equal (svexlist-eval *s03-writes-disabled-by-busy* env) '(0 0 0)))
  :hints (("Goal"
           :use (s03-three-zero-expressions-evaluate-to-three-zero-words
                 s03-the-busy-packet-specialization-disables-append-start-and-seed
                 s03-the-busy-packet-write-evaluation-uses-the-known-busy-input
                 (:instance s03-setting-sampler-busy-to-its-measured-value-keeps-the-environment
                            (vars (svexlist-vars *s03-writes-disabled-by-busy*)))
                 (:instance svexlist-eval-when-envs-agree
                            (x *s03-writes-disabled-by-busy*)
                            (env1 (acons "sample_busy" 1 env)) (env2 env)))
           :in-theory (theory 'minimal-theory)))))

(local (defthmd s03-packet-write-contact-values-are-the-local-write-projections
  (let* ((pre (mv-nth 1 (s03-source-edge env)))
         (local (pairlis$ *s03-packet-inputs* (s03-measured-paths *s03-packet-inputs* pre))))
    (equal (s03-measured-paths '("append_ok" "start" "seed_write") pre)
           (svexlist-eval *s03-writes-disabled-by-busy* local)))
  :hints (("Goal"
           :use (stories260k-fit03-source-packet-output-contacts-use-the-measured-byte-and-control-state
                 (:instance s03-packet-output-start-and-seed-contacts-are-the-specified-positions
                            (pre (mv-nth 1 (s03-source-edge env))))
                 (:instance s03-the-gated-packet-writes-are-the-corresponding-local-output-equations
                            (env (pairlis$ *s03-packet-inputs* (s03-measured-paths *s03-packet-inputs*
                                                           (mv-nth 1 (s03-source-edge env)))))))
           :in-theory (union-theories '(s03-packet-observed-control-values) (theory 'minimal-theory))))))

(defthm stories260k-fit03-measured-busy-sampler-disables-append-restart-and-seed-writes
  (let* ((pre (mv-nth 1 (s03-source-edge env)))
         (busy (svex-env-lookup "sample_busy" pre)))
    (implies (equal busy 1)
      (equal (s03-measured-paths '("append_ok" "start" "seed_write") pre) '(0 0 0))))
  :hints (("Goal"
           :use (s03-packet-write-contact-values-are-the-local-write-projections
                 (:instance s03-packet-output-start-and-seed-contacts-are-the-specified-positions
                            (pre (mv-nth 1 (s03-source-edge env))))
                 (:instance s03-the-three-local-packet-writes-are-zero-when-the-sampler-is-busy
                            (env (pairlis$ *s03-packet-inputs* (s03-measured-paths *s03-packet-inputs*
                                                           (mv-nth 1 (s03-source-edge env)))))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
