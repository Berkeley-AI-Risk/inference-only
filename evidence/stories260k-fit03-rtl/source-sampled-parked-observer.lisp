(in-package "SV")
(include-book "source-sampled-quiet-core-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parked-iterative-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/env-ops" :dir :system))
(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

(local (defthmd s03-a-key-outside-the-added-probe-equations-is-unbound-in-the-overlay
  (implies (and (svar-p key) (not (member-equal key (svex-alist-keys equations))))
    (not (svex-env-boundp key (svex-alist-eval equations env))))
  :hints (("Goal"
           :in-theory (enable svex-env-boundp-of-svex-alist-eval svex-lookup
                              acl2::alist-keys-member-hons-assoc-equal)))))

(local (defthmd s03-measured-pins-outside-an-overlay-preserve-their-raw-values
  (implies (not (intersectp-equal (s03-output-keys paths) (svex-alist-keys equations)))
    (equal (s03-measured-paths paths (append (svex-alist-eval equations env) base))
           (s03-measured-paths paths base)))
  :hints (("Goal"
           :induct (len paths)
           :in-theory (e/d (s03-output-keys s03-measured-paths intersectp-equal
                            svex-env-lookup-of-append s03-a-key-outside-the-added-probe-equations-is-unbound-in-the-overlay)
                           (svex-env-lookup svex-alist-eval svex-alist-keys svex-env-boundp))))))

(local (defthmd s03-the-parked-gates-use-only-base-probe-paths
  (not (intersectp-equal (s03-output-keys *s03-parked-core-observed-gate-paths*)
                         (svex-alist-keys *s03-extra-core-effect-probe-equations*)))
  :hints (("Goal"
           :in-theory (union-theories '((:e intersectp-equal) (:e s03-output-keys) (:e svex-alist-keys))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-base-parked-gate-vector-is-preserved-by-the-core-observer-overlay
  (equal (s03-measured-paths *s03-parked-core-observed-gate-paths*
                            (mv-nth 0 (s03-core-effect-probe-pair env pre post)))
         (s03-measured-paths *s03-parked-core-observed-gate-paths* pre))
  :hints (("Goal"
           :use (s03-the-parked-gates-use-only-base-probe-paths
                 (:instance s03-measured-pins-outside-an-overlay-preserve-their-raw-values
                            (paths *s03-parked-core-observed-gate-paths*)
                            (equations *s03-extra-core-effect-probe-equations*)
                            (env (acons "clk" 0 env)) (base pre)))
           :in-theory (union-theories '(s03-core-effect-probe-pair mv-nth car-cons (:e zp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-two-absent-iterative-busy-bits-disable-the-post-edge-issue-probes
  (implies (equal (s03-measured-paths *s03-core-issue-busy-paths* post) '(0 0))
    (and (equal (s260-pin '("core" "divider" . "busy_q") post) 0)
         (equal (s260-pin '("core" "root" . "busy_q") post) 0)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s260-pin cons-equal (:e svar) (:e equal) (:e endp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-parked-issue-bindings-include-the-literal-zero-core-busy-word
  (implies (s260-binding-agrees-p *s03-parked-issue-busy-bindings* env)
    (equal (svex-env-lookup *s03-parked-observer-busy-key* env) 0))
  :hints (("Goal"
           :in-theory (e/d (s260-binding-agrees-p) (svex-env-lookup))))))

(defthmd s03-the-parked-core-with-idle-iterative-engines-emits-no-core-work
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv core-pre core-post) (s03-core-effect-probe-pair env pre post)))
    (implies (s260-binding-agrees-p *s03-parked-issue-busy-bindings* env)
      (equal (s03-core-effect-observation core-pre core-post owner earlier-reads)
             (mv nil nil (s260-tape-row t core-pre core-post)))))
  :hints (("Goal"
           :use (s03-the-parked-issue-bindings-include-the-literal-zero-core-busy-word
                 s03-all-ordinary-work-enables-are-zero-on-a-physically-parked-core-clock
                 s03-the-parked-core-busy-bindings-keep-both-physical-iterative-engines-idle
                 (:instance s03-the-base-parked-gate-vector-is-preserved-by-the-core-observer-overlay
                            (pre (mv-nth 1 (s03-work-edge env))) (post (mv-nth 2 (s03-work-edge env))))
                 (:instance s03-the-extended-work-observer-post-snapshot-reads-the-certified-iterative-busy-values
                            (pre (mv-nth 1 (s03-work-edge env))) (post (mv-nth 2 (s03-work-edge env))))
                 (:instance s03-zero-observed-pins-are-exactly-the-zero-vector
                            (paths *s03-parked-core-observed-gate-paths*)
                            (sample (mv-nth 0 (s03-core-effect-probe-pair env (mv-nth 1 (s03-work-edge env))
                                                                                      (mv-nth 2 (s03-work-edge env))))))
                 (:instance s03-the-two-absent-iterative-busy-bits-disable-the-post-edge-issue-probes
                            (post (mv-nth 1 (s03-core-effect-probe-pair env (mv-nth 1 (s03-work-edge env))
                                                                                    (mv-nth 2 (s03-work-edge env))))))
                 (:instance s03-zeroed-core-work-gates-preserve-only-the-physical-tape-write-row
                            (pre (mv-nth 0 (s03-core-effect-probe-pair env (mv-nth 1 (s03-work-edge env))
                                                                                   (mv-nth 2 (s03-work-edge env)))))
                            (post (mv-nth 1 (s03-core-effect-probe-pair env (mv-nth 1 (s03-work-edge env))
                                                                                    (mv-nth 2 (s03-work-edge env)))))))
           :in-theory (union-theories '((:e repeat) (:e len)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
