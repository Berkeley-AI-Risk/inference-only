(in-package "SV")
(include-book "source-sampled-clear-work-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-quiet-core-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/env-ops" :dir :system))
(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

(local (defthmd s03-the-work-clear-probes-are-disjoint-from-the-added-core-equations
  (not (intersectp-equal (s03-output-keys *s03-cleared-observed-work-paths*)
                         (svex-alist-keys *s03-extra-core-effect-probe-equations*)))
  :hints (("Goal"
           :in-theory (union-theories '((:e intersectp-equal) (:e s03-output-keys) (:e svex-alist-keys))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-clear-probe-key-outside-the-overlay-equations-keeps-its-value
  (implies (and (svar-p key) (not (member-equal key (svex-alist-keys equations))))
    (equal (svex-env-lookup key (append (svex-alist-eval equations env) base))
           (svex-env-lookup key base)))
  :hints (("Goal"
           :in-theory (enable svex-env-lookup-of-append svex-env-boundp-of-svex-alist-eval
                              svex-lookup acl2::alist-keys-member-hons-assoc-equal)))))

(local (defthmd s03-measured-clear-probes-keep-their-values-under-a-disjoint-overlay
  (implies (not (intersectp-equal (s03-output-keys paths) (svex-alist-keys equations)))
    (equal (s03-measured-paths paths (append (svex-alist-eval equations env) base))
           (s03-measured-paths paths base)))
  :hints (("Goal" :induct (len paths)
           :in-theory (e/d (s03-output-keys s03-measured-paths intersectp-equal
                            s03-a-clear-probe-key-outside-the-overlay-equations-keeps-its-value)
                           (svex-env-lookup svex-alist-eval svex-alist-keys))))))

(local (defthmd s03-the-observer-overlay-preserves-the-clear-work-probe-vector
  (equal (s03-measured-paths *s03-cleared-observed-work-paths* (mv-nth 0 (s03-core-effect-probe-pair env pre post)))
         (s03-measured-paths *s03-cleared-observed-work-paths* pre))
  :hints (("Goal"
           :use (s03-the-work-clear-probes-are-disjoint-from-the-added-core-equations
                 (:instance s03-measured-clear-probes-keep-their-values-under-a-disjoint-overlay
                            (paths *s03-cleared-observed-work-paths*)
                            (equations *s03-extra-core-effect-probe-equations*)
                            (env (acons "clk" 0 env)) (base pre)))
           :in-theory (union-theories '(s03-core-effect-probe-pair mv-nth car-cons (:e zp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-two-clear-post-busy-contacts-are-both-disabled
  (implies (equal (s03-measured-paths *s03-core-issue-busy-paths* post) '(0 0))
    (and (equal (s260-pin '("core" "divider" . "busy_q") post) 0)
         (equal (s260-pin '("core" "root" . "busy_q") post) 0)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s260-pin cons-equal (:e svar) (:e equal) (:e endp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-clear-gate-vector-includes-the-seed-write-and-sampler-done-probes
  (implies (s03-all-observed-pins-zero-p *s03-cleared-observed-work-paths* pre)
    (and (equal (s260-pin "seed_write" pre) 0)
         (equal (s260-pin "done" pre) 0)))
  :hints (("Goal"
           :use ((:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (path "seed_write") (paths *s03-cleared-observed-work-paths*) (sample pre))
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (path "done") (paths *s03-cleared-observed-work-paths*) (sample pre)))
           :in-theory (union-theories '((:e member-equal)) (theory 'minimal-theory))))))

(defthmd s03-an-accepted-physical-clear-emits-no-observed-core-or-tape-work
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv core-pre core-post) (s03-core-effect-probe-pair env pre post)))
    (implies (equal (s260-pin "clear" pre) 1)
      (and (equal (s03-core-effect-observation core-pre core-post owner earlier-reads) (mv nil nil nil))
           (equal (s260-pin "seed_write" pre) 0)
           (equal (s260-pin "done" pre) 0))))
  :hints (("Goal"
           :use (s03-the-observed-clear-clock-suppresses-all-measured-work-and-tape-writes
                 (:instance s03-the-clear-gate-vector-includes-the-seed-write-and-sampler-done-probes
                            (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-the-observer-overlay-preserves-the-clear-work-probe-vector
                            (pre (mv-nth 1 (s03-work-edge env))) (post (mv-nth 2 (s03-work-edge env))))
                 (:instance s03-the-extended-work-observer-post-snapshot-reads-the-certified-iterative-busy-values
                            (pre (mv-nth 1 (s03-work-edge env))) (post (mv-nth 2 (s03-work-edge env))))
                 (:instance s03-zero-observed-pins-are-exactly-the-zero-vector
                            (paths *s03-cleared-observed-work-paths*) (sample (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-zero-observed-pins-are-exactly-the-zero-vector
                            (paths *s03-cleared-observed-work-paths*)
                            (sample (mv-nth 0 (s03-core-effect-probe-pair env
                                               (mv-nth 1 (s03-work-edge env)) (mv-nth 2 (s03-work-edge env))))))
                 (:instance s03-zero-observed-pins-hold-for-a-subset
                            (paths *s03-parked-core-observed-gate-paths*)
                            (all *s03-cleared-observed-work-paths*)
                            (sample (mv-nth 0 (s03-core-effect-probe-pair env
                                               (mv-nth 1 (s03-work-edge env)) (mv-nth 2 (s03-work-edge env))))))
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (path '("tape_ram" . "CEA")) (paths *s03-cleared-observed-work-paths*)
                            (sample (mv-nth 0 (s03-core-effect-probe-pair env
                                               (mv-nth 1 (s03-work-edge env)) (mv-nth 2 (s03-work-edge env)))))))
           :in-theory (union-theories '(s03-the-two-clear-post-busy-contacts-are-both-disabled
                                        s03-zeroed-core-work-gates-preserve-only-the-physical-tape-write-row
                                        s260-tape-row s260-observed-lane
                                        (:e subsetp-equal) (:e member-equal) (:e equal) (:e len) (:e repeat))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
