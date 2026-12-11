(in-package "SV")
(include-book "source-sampled-core-observer-probes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-engine-probes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-projection" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "centaur/sv/svex/env-ops" :dir :system))

(defconst *s03-observed-reset-pre-paths*
  (append '("rst_n" "clear" "seed_write")
          (set-difference-equal *s260-work-enable-paths*
            '(("core" . "done")
              ("core" "divider" . "request_valid_i") ("core" "divider" . "response_ready_i")
              ("core" "root" . "request_valid_i") ("core" "root" . "response_ready_i")))))

(local (defthmd s03-a-configured-reset-environment-binds-the-released-work-input-to-zero
  (implies (equal (car pins) 0)
    (s260-binding-agrees-p '(("rst_n" . 0)) (s03-source-edge-environment prior pins common)))
  :hints (("Goal"
           :in-theory (enable s260-binding-agrees-p s03-source-edge-environment acons
                              svex-env-lookup-of-cons-split)))))

(local (defthmd s03-observer-gate-equations-specialize-to-reset-values
  (and (s03-known-measured-paths-p *s03-observed-reset-pre-paths* *s03-work-probe-equations*)
       (s03-known-measured-paths-p '("uart_tx") *s03-work-probe-equations*)
       (s03-four-state-list-equal-p
        (s260-specialize-expressions (s03-work-low-equations *s03-observed-reset-pre-paths*) '(("rst_n" . 0)))
        (repeat (len *s03-observed-reset-pre-paths*) 0))
       (s03-four-state-list-equal-p
        (s260-specialize-expressions (s03-work-high-equations '("uart_tx")) '(("rst_n" . 0)))
        '(1))
       (s03-four-state-list-equal-p
        (s260-specialize-expressions (s03-iterative-high-equations *s03-core-issue-busy-paths*) '(("rst_n" . 0)))
        '(0 0)))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-known-measured-paths-p) (:e s03-four-state-list-equal-p)
                                        (:e s03-work-low-equations) (:e s03-work-high-equations)
                                        (:e s03-iterative-high-equations) (:e s260-specialize-expressions)
                                        (:e repeat) (:e len))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-evaluation-of-a-zero-probe-vector-always-returns-that-vector
  (equal (svexlist-eval (repeat count 0) env) (repeat count 0))
  :hints (("Goal" :induct (repeat count 0)
           :in-theory (enable repeat svexlist-eval)))))

(defthm stories260k-fit03-an-asserted-source-reset-suppresses-all-observed-work-enables-and-drives-idle-tx
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv & pre post) (s03-work-edge env)))
    (implies (equal (car pins) 0)
      (and (equal (s03-measured-paths *s03-observed-reset-pre-paths* pre)
                  (repeat (len *s03-observed-reset-pre-paths*) 0))
           (equal (s03-measured-paths '("uart_tx") post) '(1))
           (equal (s03-iterative-post *s03-core-issue-busy-paths* env) '(0 0)))))
  :hints (("Goal"
           :use (s03-a-configured-reset-environment-binds-the-released-work-input-to-zero
                 s03-observer-gate-equations-specialize-to-reset-values
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (paths *s03-observed-reset-pre-paths*) (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-work-high-equations-denote-the-expanded-post-probes
                            (paths '("uart_tx")) (env (s03-source-edge-environment prior pins common)))
                 (:instance s260-specialized-expressions-denote
                            (xs (s03-work-low-equations *s03-observed-reset-pre-paths*)) (bindings '(("rst_n" . 0)))
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s260-specialized-expressions-denote
                            (xs (s03-work-high-equations '("uart_tx"))) (bindings '(("rst_n" . 0)))
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s260-specialized-expressions-denote
                            (xs (s03-iterative-high-equations *s03-core-issue-busy-paths*)) (bindings '(("rst_n" . 0)))
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-four-state-list-equal-denotes
                            (xs (s260-specialize-expressions (s03-work-low-equations *s03-observed-reset-pre-paths*)
                                                          '(("rst_n" . 0))))
                            (ys (repeat (len *s03-observed-reset-pre-paths*) 0))
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-four-state-list-equal-denotes
                            (xs (s260-specialize-expressions (s03-work-high-equations '("uart_tx"))
                                                          '(("rst_n" . 0))))
                            (ys '(1)) (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-four-state-list-equal-denotes
                            (xs (s260-specialize-expressions (s03-iterative-high-equations *s03-core-issue-busy-paths*)
                                                          '(("rst_n" . 0))))
                            (ys '(0 0)) (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-evaluation-of-a-zero-probe-vector-always-returns-that-vector s03-iterative-post
                                        svexlist-eval-of-cons svexlist-eval-nil svex-eval-of-quoted
                                        (:e svar-p) (:e svex-kind) (:e svex-quote->val))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)

(defthmd s03-disabled-core-issue-with-idle-iterative-post-ports-emits-no-arithmetic-issue
  (implies (and (equal (s260-core-pin "issue" pre) 0)
                (equal (s260-pin '("core" "divider" . "busy_q") post) 0)
                (equal (s260-pin '("core" "root" . "busy_q") post) 0))
    (equal (s260-issued-computation pre post) nil))
  :hints (("Goal"
           :in-theory (union-theories '(s260-issued-computation s260-engine-launch (:e eql) (:e append))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-extra-work-observer-and-iterative-projections-use-the-same-busy-signals
  (and (s03-known-measured-paths-p *s03-core-issue-busy-paths* *s03-extra-core-effect-probe-equations*)
       (s03-known-measured-paths-p *s03-core-issue-busy-paths* *s03-iterative-probe-equations*)
       (equal (s03-lookup-equations (s03-output-keys *s03-core-issue-busy-paths*)
                                   *s03-extra-core-effect-probe-equations*)
              (s03-lookup-equations (s03-output-keys *s03-core-issue-busy-paths*)
                                   *s03-iterative-probe-equations*)))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-known-measured-paths-p) (:e s03-lookup-equations)
                                        (:e s03-output-keys) (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-extending-a-snapshot-keeps-the-directly-measured-iterative-busy-values
  (let* ((eqs *s03-extra-core-effect-probe-equations*)
         (sample (svex-alist-eval eqs env)))
    (equal (s03-measured-paths *s03-core-issue-busy-paths* (append sample original))
           (s03-measured-paths *s03-core-issue-busy-paths* sample)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths svex-env-lookup-of-append
                                        svex-env-boundp-of-svex-alist-eval (:e svex-lookup) (:e svar))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-extended-work-observer-post-snapshot-reads-the-certified-iterative-busy-values
  (equal (s03-measured-paths *s03-core-issue-busy-paths*
                            (mv-nth 1 (s03-core-effect-probe-pair env pre post)))
         (s03-iterative-post *s03-core-issue-busy-paths* env))
  :hints (("Goal"
           :use (s03-extra-work-observer-and-iterative-projections-use-the-same-busy-signals
                 (:instance s03-the-iterative-probes-observe-both-phases-of-the-exact-source-clock
                            (paths *s03-core-issue-busy-paths*))
                 (:instance s03-measured-paths-denote
                            (paths *s03-core-issue-busy-paths*) (equations *s03-extra-core-effect-probe-equations*)
                            (env (s03-engine-rising-env env)))
                 (:instance s03-measured-paths-denote
                            (paths *s03-core-issue-busy-paths*) (equations *s03-iterative-probe-equations*)
                            (env (s03-engine-rising-env env)))
                 (:instance s03-extending-a-snapshot-keeps-the-directly-measured-iterative-busy-values
                            (env (s03-engine-rising-env env)) (original post)))
           :in-theory (union-theories '(s03-core-effect-probe-pair mv-nth car-cons cdr-cons
                                        (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
