(in-package "SV")
(include-book "source-sampler-quiet-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-probe-cut"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

(defconst *s03-busy-disabled-command-paths* '("append_ok" "start" "seed_write"))

(local (defthmd s03-the-busy-command-gates-are-the-actual-service-output-equations
  (s03-pre-probe-cut-p *s03-packet-inputs* *s03-packet-inputs*
                       *s03-busy-disabled-command-paths* *s03-writes-disabled-by-busy*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p))
                                            (theory 'minimal-theory))))))

(local (defthmd s03-either-asserted-busy-input-forces-the-three-command-gates-to-zero
  (implies (member-equal busy-port '("core_busy" "sample_busy"))
    (s03-four-state-list-equal-p
     (svexlist-compose *s03-writes-disabled-by-busy* (list (cons busy-port 1)))
     '(0 0 0)))
  :hints (("Goal"
           :in-theory (union-theories '(member-equal (:e svexlist-compose) (:e s03-four-state-list-equal-p)
                                        car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-known-asserted-busy-input-does-not-change-the-environment
  (implies (and (svar-p busy-port) (equal (svex-env-lookup busy-port env) 1))
    (svex-envs-agree keys (acons busy-port 1 env) env))
  :hints (("Goal"
           :in-theory (enable svex-envs-agree-by-witness svex-env-lookup-of-cons-split acons)))))

(local (defthmd s03-asserted-busy-rebinding-evaluates-to-the-same-constant-prefix
  (implies (svar-p busy-port)
    (equal (append (svex-alist-eval (list (cons busy-port 1)) env) env)
           (acons busy-port 1 env)))
  :hints (("Goal"
           :in-theory (enable svex-alist-eval svex-alist-eval-aux svex-eval-of-quoted acons)))))

(local (defthmd s03-zero-command-expressions-evaluate-to-zero-outputs
  (equal (svexlist-eval '(0 0 0) env) '(0 0 0))
  :hints (("Goal" :in-theory (enable svexlist-eval svex-eval svex-kind svex-quote->val)))))

(local (defthmd s03-forcing-a-known-busy-port-evaluates-the-three-gates-to-zero
  (implies (and (member-equal busy-port '("core_busy" "sample_busy"))
                (equal (svex-env-lookup busy-port env) 1))
    (equal (svexlist-eval *s03-writes-disabled-by-busy* env) '(0 0 0)))
  :hints (("Goal"
           :use (s03-either-asserted-busy-input-forces-the-three-command-gates-to-zero
                 (:instance s03-four-state-list-equal-denotes
                            (xs (svexlist-compose *s03-writes-disabled-by-busy* (list (cons busy-port 1))))
                            (ys '(0 0 0)))
                 (:instance svexlist-eval-when-envs-agree
                            (x *s03-writes-disabled-by-busy*) (env1 (acons busy-port 1 env)) (env2 env))
                 (:instance s03-a-known-asserted-busy-input-does-not-change-the-environment
                            (keys (svexlist-vars *s03-writes-disabled-by-busy*))))
           :in-theory (union-theories '(svexlist-eval-of-svexlist-compose
                                        s03-asserted-busy-rebinding-evaluates-to-the-same-constant-prefix
                                        s03-zero-command-expressions-evaluate-to-zero-outputs (:e svar-p)
                                        acons car-cons cdr-cons (:e equal) member-equal)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-either-physical-busy-contact-disables-append-step-launch-and-seed-write
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (or (equal (svex-env-lookup "core_busy" pre) 1)
                 (equal (svex-env-lookup "sample_busy" pre) 1))
      (equal (s03-measured-paths *s03-busy-disabled-command-paths* pre) '(0 0 0))))
  :hints (("Goal"
           :use (s03-the-busy-command-gates-are-the-actual-service-output-equations
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-packet-inputs*) (inputs *s03-packet-inputs*)
                            (outputs *s03-busy-disabled-command-paths*) (expressions *s03-writes-disabled-by-busy*))
                 (:instance s03-forcing-a-known-busy-port-evaluates-the-three-gates-to-zero
                            (busy-port "core_busy") (env (pairlis$ *s03-packet-inputs*
                                                                  (s03-measured-paths *s03-packet-inputs* (mv-nth 1 (s03-work-edge env))))))
                 (:instance s03-forcing-a-known-busy-port-evaluates-the-three-gates-to-zero
                            (busy-port "sample_busy") (env (pairlis$ *s03-packet-inputs*
                                                                    (s03-measured-paths *s03-packet-inputs* (mv-nth 1 (s03-work-edge env)))))))
           :in-theory (e/d (s03-measured-paths pairlis$ svex-env-lookup-of-cons-split
                            4vec-fix-of-4vec 4vec-p-of-svex-env-lookup)
                           (svex-env-lookup s03-work-edge svexlist-eval))))
  :rule-classes nil)
