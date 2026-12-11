(in-package "SV")
(include-book "source-head-sampler-order"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sample-response-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-running-head-service-gate-paths* '(("core" . "busy") "clear" "rst_n"))
(defconst *s03-running-head-service-gate-observations* '("core_busy" ("core" . "cancel") ("core" . "rst_n")))
(defconst *s03-running-head-shared-wires* '("busy" "clear" "rst_n"))

(local (defthmd s03-the-core-busy-clear-and-reset-service-connections-are-bound-to-their-observations
  (s03-pre-probe-cut-p *s03-running-head-shared-wires* *s03-running-head-service-gate-paths*
                       *s03-running-head-service-gate-observations* *s03-running-head-shared-wires*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-pre-probe-cut-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-service-gate-wires-are-an-identity-cut
  (equal (svexlist-eval *s03-running-head-shared-wires*
              (pairlis$ *s03-running-head-shared-wires* (s03-measured-paths *s03-running-head-service-gate-paths* pre)))
         (s03-measured-paths *s03-running-head-service-gate-paths* pre))
  :hints (("Goal"
           :in-theory (enable s03-measured-paths svexlist-eval svex-eval svex-kind svex-var->name svex-env-lookup)))))

(defthmd s03-the-measured-core-busy-clear-and-reset-aliases-follow-the-service-contacts
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (equal (s03-measured-paths *s03-running-head-service-gate-observations* pre)
           (s03-measured-paths *s03-running-head-service-gate-paths* pre)))
  :hints (("Goal"
           :use (s03-the-core-busy-clear-and-reset-service-connections-are-bound-to-their-observations
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-running-head-shared-wires*) (inputs *s03-running-head-service-gate-paths*)
                            (outputs *s03-running-head-service-gate-observations*) (expressions *s03-running-head-shared-wires*))
                 (:instance s03-the-service-gate-wires-are-an-identity-cut (pre (mv-nth 1 (s03-work-edge env)))))
           :in-theory (theory 'minimal-theory))))

(defconst *s03-loaded-seed-packet-equation* (nth 4 *s03-packet-equations*))
(defconst *s03-seed-equations-with-busy-core*
  (svexlist-rewrite-top (svexlist-compose (list *s03-loaded-seed-packet-equation*) '(("core_busy" . 1)))))

(local (defthm s03-a-busy-core-makes-the-source-packet-seed-write-equation-zero
  (equal *s03-seed-equations-with-busy-core* '(0))
  :rule-classes nil
  :hints (("Goal" :in-theory (union-theories '((:e equal)) (theory 'minimal-theory))))))

(local (defthmd s03-eval-busy-core-specialization-installs-one-busy-word
  (equal (svexlist-eval (svexlist-rewrite-top (svexlist-compose xs '(("core_busy" . 1)))) env)
         (svexlist-eval xs (acons "core_busy" 1 env)))
  :hints (("Goal"
           :in-theory (union-theories '(svexlist-rewrite-top-correct svexlist-eval-of-svexlist-compose
                                        svex-alist-eval svex-alist-eval-aux svex-eval-of-quoted
                                        (:e svar-p) (:e svex-kind) (:e svex-quote->val)
                                        acons binary-append car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-repeating-a-measured-one-on-the-core-busy-port-preserves-its-environment
  (implies (equal (svex-env-lookup "core_busy" env) 1)
    (svex-envs-agree keys (acons "core_busy" 1 env) env))
  :hints (("Goal" :in-theory (enable svex-envs-agree-by-witness svex-env-lookup)))))

(local (defthmd s03-the-measured-busy-operand-inhibits-the-local-seed-write
  (implies (equal (svex-env-lookup "core_busy" env) 1)
    (equal (svex-eval *s03-loaded-seed-packet-equation* env) 0))
  :hints (("Goal"
           :use (s03-a-busy-core-makes-the-source-packet-seed-write-equation-zero
                 (:instance s03-eval-busy-core-specialization-installs-one-busy-word (xs (list *s03-loaded-seed-packet-equation*)))
                 (:instance s03-repeating-a-measured-one-on-the-core-busy-port-preserves-its-environment
                            (keys (svexlist-vars (list *s03-loaded-seed-packet-equation*))))
                 (:instance svexlist-eval-when-envs-agree
                            (x (list *s03-loaded-seed-packet-equation*))
                            (env1 (acons "core_busy" 1 env)) (env2 env)))
           :in-theory (union-theories '((:e svexlist-compose) (:e svexlist-rewrite-top) (:e svexlist-vars)
                                        svexlist-eval-of-cons svexlist-eval-nil svex-eval-of-quoted
                                        (:e svex-kind) (:e svex-quote->val) car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-busy-operand-is-the-source-value-in-the-assembled-packet-cut
  (equal (svex-env-lookup "core_busy" (pairlis$ *s03-packet-inputs* (s03-measured-paths *s03-packet-inputs* pre)))
         (svex-env-lookup "core_busy" pre))
  :hints (("Goal" :in-theory (enable s03-measured-paths svex-env-lookup)))))

(local (defthmd s03-source-seed-write-is-the-fourth-indexed-packet-output
  (equal (nth 4 (s03-measured-paths *s03-packet-output-paths* pre))
         (svex-env-lookup "seed_write" pre))
  :hints (("Goal" :in-theory (enable s03-measured-paths nth)))))

(local (defthmd s03-the-seed-equation-occupies-the-seed-output-slot
  (equal (nth 4 (s03-packet-observed-control-values inputs))
         (svex-eval *s03-loaded-seed-packet-equation* (pairlis$ *s03-packet-inputs* inputs)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-packet-observed-control-values svexlist-eval-of-cons
                                        nth (:e zp) (:e binary-+) car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-measured-seed-output-inherits-its-packet-operand
  (implies (equal (s03-measured-paths *s03-packet-output-paths* pre) outputs)
    (equal (svex-env-lookup "seed_write" pre) (nth 4 outputs)))
  :hints (("Goal" :use s03-source-seed-write-is-the-fourth-indexed-packet-output
           :in-theory (theory 'minimal-theory)))))

(defthm stories260k-fit03-a-measured-busy-core-disables-the-physical-sampler-seed-write
  (let ((pre (mv-nth 1 (s03-source-edge env))))
    (implies (equal (svex-env-lookup "core_busy" pre) 1)
      (equal (svex-env-lookup "seed_write" pre) 0)))
  :hints (("Goal"
           :use (stories260k-fit03-source-packet-output-contacts-use-the-measured-byte-and-control-state
                 (:instance s03-the-measured-seed-output-inherits-its-packet-operand
                            (pre (mv-nth 1 (s03-source-edge env)))
                            (outputs (s03-packet-observed-control-values
                                      (s03-measured-paths *s03-packet-inputs* (mv-nth 1 (s03-source-edge env))))))
                 (:instance s03-the-measured-busy-operand-inhibits-the-local-seed-write
                            (env (pairlis$ *s03-packet-inputs* (s03-measured-paths *s03-packet-inputs* (mv-nth 1 (s03-source-edge env)))))))
           :in-theory (union-theories '(s03-busy-operand-is-the-source-value-in-the-assembled-packet-cut
                                        s03-the-seed-equation-occupies-the-seed-output-slot)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
