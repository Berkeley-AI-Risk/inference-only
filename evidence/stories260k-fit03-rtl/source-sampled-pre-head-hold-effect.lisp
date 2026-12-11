(in-package "SV")
(include-book "source-pre-head-hold-work-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-fast-engine-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-quiet-core-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-intake-memory"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/env-ops" :dir :system))
(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

(local (defthmd s03-hold-work-pins-outside-the-observer-overlay-keep-their-values
  (implies (not (intersectp-equal (s03-output-keys paths) (svex-alist-keys equations)))
    (equal (s03-measured-paths paths (append (svex-alist-eval equations env) pre))
           (s03-measured-paths paths pre)))
  :hints (("Goal" :induct (len paths)
           :in-theory (e/d (s03-output-keys s03-measured-paths intersectp-equal
                            svex-env-boundp-of-svex-alist-eval svex-env-lookup-of-append svex-lookup
                            acl2::alist-keys-member-hons-assoc-equal)
                           (svex-env-lookup svex-alist-eval svex-alist-keys svex-env-boundp))))))

(local (defthmd s03-the-issue-memory-contacts-are-outside-the-added-observer-equations
  (not (intersectp-equal (s03-output-keys *s03-issue-memory-enable-paths*)
                         (svex-alist-keys *s03-extra-core-effect-probe-equations*)))
  :hints (("Goal"
           :in-theory (union-theories '((:e intersectp-equal) (:e s03-output-keys) (:e svex-alist-keys))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-hold-enable-contacts-are-outside-the-added-observer-equations
  (not (intersectp-equal (s03-output-keys *s03-parked-core-observed-gate-paths*)
                         (svex-alist-keys *s03-extra-core-effect-probe-equations*)))
  :hints (("Goal"
           :in-theory (union-theories '((:e intersectp-equal) (:e s03-output-keys) (:e svex-alist-keys))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-core-observer-sees-no-work-enable-on-a-fast-hold-clock
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post)))
    (implies (and (member-equal age '(3 4 5 6))
                  (equal (s03-measured-paths *s03-hold-age-paths* pre) (list age)))
      (s03-all-observed-pins-zero-p *s03-parked-core-observed-gate-paths* observed-pre)))
  :hints (("Goal"
           :use (s03-the-hold-enable-contacts-are-outside-the-added-observer-equations
                 s03-the-measured-fast-hold-clock-keeps-every-core-work-enable-low
                 (:instance s03-hold-work-pins-outside-the-observer-overlay-keep-their-values
                            (paths *s03-parked-core-observed-gate-paths*)
                            (equations *s03-extra-core-effect-probe-equations*)
                            (env (acons "clk" 0 env)) (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-zero-observed-pins-are-exactly-the-zero-vector
                            (paths *s03-parked-core-observed-gate-paths*)
                            (sample (mv-nth 0 (s03-core-effect-probe-pair env (mv-nth 1 (s03-work-edge env))
                                                                         (mv-nth 2 (s03-work-edge env)))))))
           :in-theory (union-theories '(s03-core-effect-probe-pair mv-nth car-cons (:e zp) (:e len) (:e repeat))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-the-core-observer-sees-no-memory-enable-on-an-issue-clock
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post)))
    (implies (equal (s03-measured-paths *s03-hold-age-paths* pre) '(2))
      (s03-all-observed-pins-zero-p *s03-issue-memory-enable-paths* observed-pre)))
  :hints (("Goal"
           :use (s03-the-issue-memory-contacts-are-outside-the-added-observer-equations
                 s03-the-measured-issue-clock-keeps-every-core-memory-enable-low
                 (:instance s03-hold-work-pins-outside-the-observer-overlay-keep-their-values
                            (paths *s03-issue-memory-enable-paths*)
                            (equations *s03-extra-core-effect-probe-equations*)
                            (env (acons "clk" 0 env)) (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-zero-observed-pins-are-exactly-the-zero-vector
                            (paths *s03-issue-memory-enable-paths*)
                            (sample (mv-nth 0 (s03-core-effect-probe-pair env (mv-nth 1 (s03-work-edge env))
                                                                         (mv-nth 2 (s03-work-edge env)))))))
           :in-theory (union-theories '(s03-core-effect-probe-pair mv-nth car-cons (:e zp) (:e len) (:e repeat))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd s03-the-hold-age-is-the-age-in-the-full-cursor-observation
  (implies (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre)
                  (list 1 0 pc age i j k ell pos limit))
    (equal (s03-measured-paths *s03-hold-age-paths* pre) (list age)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths cons-equal car-cons cdr-cons
                                        (:e svar) (:e endp))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-saved-issue-cursor-measures-no-memory-enables-in-the-core-observer
  (b* ((env (s03-source-edge-environment prior pin common))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post)))
    (implies (equal (s03-pre-head-saved-cursor prior)
                    (list 1 0 pc 2 i j k ell pos limit))
      (s03-all-observed-pins-zero-p *s03-issue-memory-enable-paths* observed-pre)))
  :hints (("Goal"
           :use ((:instance s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge (pins pin))
                 (:instance s03-the-hold-age-is-the-age-in-the-full-cursor-observation
                            (age 2) (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                 (:instance s03-the-core-observer-sees-no-memory-enable-on-an-issue-clock
                            (env (s03-source-edge-environment prior pin common))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t)))

(defthmd s03-the-released-fast-hold-clock-emits-no-observed-core-effect
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv next pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 pc age i j k ell pos limit)))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (< pc 98) (not (member-equal (car (s14-progress-decode pc pos)) '(9 11)))
                  (member-equal age '(3 4 5 6))
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                  (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior)))
      (equal (s03-observed-core-edge prior pin owner earlier-reads)
             (mv next nil nil (s260-tape-row t observed-pre observed-post)))))
  :hints (("Goal"
           :use ((:instance s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge
                            (pins pin) (common (s260-source-configuration)))
                 (:instance s03-the-hold-age-is-the-age-in-the-full-cursor-observation
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                                             prior pin (s260-source-configuration))))))
                 (:instance s03-a-released-noniterative-pre-head-clock-keeps-both-engine-observations-idle
                            (common (s260-source-configuration)))
                 (:instance s03-the-core-observer-sees-no-work-enable-on-a-fast-hold-clock
                            (env (s03-source-edge-environment prior pin (s260-source-configuration))))
                 (:instance s03-zeroed-core-work-gates-preserve-only-the-physical-tape-write-row
                            (pre (mv-nth 0 (s03-core-effect-probe-pair
                                             (s03-source-edge-environment prior pin (s260-source-configuration))
                                             (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                                                       prior pin (s260-source-configuration))))
                                             (mv-nth 2 (s03-work-edge (s03-source-edge-environment
                                                                       prior pin (s260-source-configuration)))))))
                            (post (mv-nth 1 (s03-core-effect-probe-pair
                                              (s03-source-edge-environment prior pin (s260-source-configuration))
                                              (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                                                        prior pin (s260-source-configuration))))
                                              (mv-nth 2 (s03-work-edge (s03-source-edge-environment
                                                                        prior pin (s260-source-configuration)))))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-observed-core-edge (:e equal)) (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd s03-the-reference-emits-no-effect-at-any-nonretiring-hold-age
  (implies (and (< 2 (nfix (acl2::tp-get :age sampled)))
                (not (acl2::s03-reference-clock-retires-instruction-p rom sampled)))
    (equal (mv-nth 1 (acl2::ts-core-clock rom sampled)) nil))
  :hints (("Goal"
           :in-theory (enable acl2::s03-reference-clock-retires-instruction-p acl2::ts-core-clock)
           :do-not-induct t))))

(defthmd stories260k-fit03-the-released-fast-hold-clock-matches-the-empty-reference-core-effect
  (b* ((rom (acl2::stories260k-fixed-rom))
       (env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre &) (s03-work-edge env))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (owner (acl2::tp-get :owner sampled)))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled))
                  (< pc 98) (not (member-equal (car (s14-progress-decode pc pos)) '(9 11)))
                  (member-equal age '(3 4 5 6))
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                  (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior)))
      (equal (mv-nth 1 (s03-observed-core-edge prior pin owner earlier-reads))
             (mv-nth 1 (acl2::ts-core-clock rom sampled)))))
  :hints (("Goal"
           :use ((:instance s03-the-released-fast-hold-clock-emits-no-observed-core-effect
                            (owner (acl2::tp-get :owner sampled)))
                 (:instance stories260k-fit03-the-sampled-reference-active-instruction-and-clock-match-the-pre-head-access-table
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-the-sampled-and-source-pre-head-retirement-clocks-agree
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-the-reference-emits-no-effect-at-any-nonretiring-hold-age
                            (rom (acl2::stories260k-fixed-rom))))
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p member-equal mv-nth
                                        car-cons cdr-cons (:e equal) (:e nfix) (:e <) (:e consp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
