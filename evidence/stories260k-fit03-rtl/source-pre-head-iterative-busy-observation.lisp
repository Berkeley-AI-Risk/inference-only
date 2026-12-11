(in-package "SV")
(include-book "source-pre-head-iterative-slot-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-observed-reset-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "centaur/sv/svex/env-ops" :dir :system))

(local (defthmd s03-iterative-before-and-extra-work-bind-the-same-busy-paths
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

(local (defthmd s03-the-iterative-before-observer-snapshot-keeps-the-added-busy-paths
  (let* ((eqs *s03-extra-core-effect-probe-equations*)
         (sample (svex-alist-eval eqs env)))
    (equal (s03-measured-paths *s03-core-issue-busy-paths* (append sample original))
           (s03-measured-paths *s03-core-issue-busy-paths* sample)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths svex-env-lookup-of-append
                                        svex-env-boundp-of-svex-alist-eval (:e svex-lookup) (:e svar))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-work-observer-pre-snapshot-reads-the-certified-iterative-busy-values
  (equal (s03-measured-paths *s03-core-issue-busy-paths*
                            (mv-nth 0 (s03-core-effect-probe-pair env pre post)))
         (s03-iterative-pre *s03-core-issue-busy-paths* env))
  :hints (("Goal"
           :use (s03-iterative-before-and-extra-work-bind-the-same-busy-paths
                 (:instance s03-the-iterative-probes-observe-both-phases-of-the-exact-source-clock
                            (paths *s03-core-issue-busy-paths*))
                 (:instance s03-measured-paths-denote
                            (paths *s03-core-issue-busy-paths*) (equations *s03-extra-core-effect-probe-equations*)
                            (env (acons "clk" 0 env)))
                 (:instance s03-measured-paths-denote
                            (paths *s03-core-issue-busy-paths*) (equations *s03-iterative-probe-equations*)
                            (env (acons "clk" 0 env)))
                 (:instance s03-the-iterative-before-observer-snapshot-keeps-the-added-busy-paths
                            (env (acons "clk" 0 env)) (original pre)))
           :in-theory (union-theories '(s03-core-effect-probe-pair mv-nth car-cons cdr-cons
                                        (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-the-observed-iterative-busy-words-start-the-two-pre-edge-register-vectors
  (let ((observed-pre (mv-nth 0 (s03-core-effect-probe-pair env pre post))))
    (and (equal (s260-pin '("core" "divider" . "busy_q") observed-pre)
                (car (s03-iterative-pre (s260-engine-all-paths :divider) env)))
         (equal (s260-pin '("core" "root" . "busy_q") observed-pre)
                (car (s03-iterative-pre (s260-engine-all-paths :root) env)))))
  :hints (("Goal"
           :use (s03-the-work-observer-pre-snapshot-reads-the-certified-iterative-busy-values
                 (:instance s03-the-iterative-probes-observe-both-phases-of-the-exact-source-clock
                            (paths *s03-core-issue-busy-paths*))
                 (:instance s03-the-iterative-probes-observe-both-phases-of-the-exact-source-clock
                            (paths (s260-engine-all-paths :divider)))
                 (:instance s03-the-iterative-probes-observe-both-phases-of-the-exact-source-clock
                            (paths (s260-engine-all-paths :root))))
           :in-theory (union-theories '(s03-measured-paths s260-pin car-cons cdr-cons cons-equal
                                        (:e s03-known-measured-paths-p) (:e s260-engine-all-paths)
                                        (:e svar) (:e endp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-observed-iterative-busy-words-start-the-two-post-edge-register-vectors
  (let ((observed-post (mv-nth 1 (s03-core-effect-probe-pair env pre post))))
    (and (equal (s260-pin '("core" "divider" . "busy_q") observed-post)
                (car (s03-iterative-post (s260-engine-all-paths :divider) env)))
         (equal (s260-pin '("core" "root" . "busy_q") observed-post)
                (car (s03-iterative-post (s260-engine-all-paths :root) env)))))
  :hints (("Goal"
           :use (s03-the-extended-work-observer-post-snapshot-reads-the-certified-iterative-busy-values
                 (:instance s03-the-iterative-probes-observe-both-phases-of-the-exact-source-clock
                            (paths *s03-core-issue-busy-paths*))
                 (:instance s03-the-iterative-probes-observe-both-phases-of-the-exact-source-clock
                            (paths (s260-engine-all-paths :divider)))
                 (:instance s03-the-iterative-probes-observe-both-phases-of-the-exact-source-clock
                            (paths (s260-engine-all-paths :root))))
           :in-theory (union-theories '(s03-measured-paths s260-pin car-cons cdr-cons cons-equal
                                        (:e s03-known-measured-paths-p) (:e s260-engine-all-paths)
                                        (:e svar) (:e endp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-work-observer-reads-both-engines-busy-bits-from-the-before-and-after-saved-states
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (divider '("core" "divider" . "busy_q"))
       (root '("core" "root" . "busy_q")))
    (implies (equal (car pins) 1)
      (and (equal (s260-pin divider observed-pre) (car (s03-iterative-engine-saved :divider prior)))
           (equal (s260-pin root observed-pre) (car (s03-iterative-engine-saved :root prior)))
           (equal (s260-pin divider observed-post) (car (s03-iterative-engine-saved :divider next)))
           (equal (s260-pin root observed-post) (car (s03-iterative-engine-saved :root next))))))
  :hints (("Goal"
           :use ((:instance s03-the-observed-iterative-busy-words-start-the-two-pre-edge-register-vectors
                            (env (s03-source-edge-environment prior pins common))
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (post (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-observed-iterative-busy-words-start-the-two-post-edge-register-vectors
                            (env (s03-source-edge-environment prior pins common))
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (post (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance stories260k-fit03-the-released-divider-and-root-registers-follow-the-checked-source-transition
                            (engine :divider))
                 (:instance stories260k-fit03-the-released-divider-and-root-registers-follow-the-checked-source-transition
                            (engine :root)))
           :in-theory (union-theories '((:e member-eq) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
