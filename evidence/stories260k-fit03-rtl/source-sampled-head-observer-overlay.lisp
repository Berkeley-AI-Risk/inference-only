(in-package "SV")
(include-book "source-sampled-head-engine-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-iterative-busy-observation"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/env-ops" :dir :system))
(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

(local (defthmd s03-a-base-work-port-is-unbound-in-a-disjoint-observer-overlay
  (implies (and (svar-p key) (not (member-equal key (svex-alist-keys equations))))
    (not (svex-env-boundp key (svex-alist-eval equations env))))
  :hints (("Goal"
           :in-theory (enable svex-env-boundp-of-svex-alist-eval svex-lookup
                              acl2::alist-keys-member-hons-assoc-equal)))))

(local (defthmd s03-an-observer-overlay-keeps-each-disjoint-measured-base-port
  (implies (not (intersectp-equal (s03-output-keys paths) (svex-alist-keys equations)))
    (equal (s03-measured-paths paths (append (svex-alist-eval equations env) base))
           (s03-measured-paths paths base)))
  :hints (("Goal"
           :induct (len paths)
           :in-theory (e/d (s03-output-keys s03-measured-paths intersectp-equal svex-env-lookup-of-append
                            s03-a-base-work-port-is-unbound-in-a-disjoint-observer-overlay)
                           (svex-env-lookup svex-alist-eval svex-alist-keys svex-env-boundp))))))

(defthmd s03-the-core-observer-keeps-work-ports-outside-its-extra-probe-inventory
  (implies (not (intersectp-equal (s03-output-keys paths) (svex-alist-keys *s03-extra-core-effect-probe-equations*)))
    (and (equal (s03-measured-paths paths (mv-nth 0 (s03-core-effect-probe-pair env pre post)))
                (s03-measured-paths paths pre))
         (equal (s03-measured-paths paths (mv-nth 1 (s03-core-effect-probe-pair env pre post)))
                (s03-measured-paths paths post))))
  :hints (("Goal"
           :use ((:instance s03-an-observer-overlay-keeps-each-disjoint-measured-base-port
                            (equations *s03-extra-core-effect-probe-equations*) (env (acons "clk" 0 env)) (base pre))
                 (:instance s03-an-observer-overlay-keeps-each-disjoint-measured-base-port
                            (equations *s03-extra-core-effect-probe-equations*) (env (s03-engine-rising-env env)) (base post)))
           :in-theory (union-theories '(s03-core-effect-probe-pair mv-nth car-cons cdr-cons (:e zp))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-a-typed-idle-head-engine-has-zero-saved-busy
  (implies (s03-typed-idle-engine-p engine regs) (equal (car regs) 0))
  :hints (("Goal"
           :in-theory (union-theories '(s03-typed-idle-engine-p s14-root-cold s14-div-cold car-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-released-head-observer-measures-both-iterative-engines-idle-before-and-after-the-clock
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (divider '("core" "divider" . "busy_q"))
       (root '("core" "root" . "busy_q")))
    (implies (and (equal (car pins) 1) (s03-head-live-cursor-p (s03-head-saved-cursor prior))
                  (equal (s03-core-saved-fault prior) 0) (s03-head-reset-released-and-not-cancelled-p pre)
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                  (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior)))
      (and (equal (s260-pin divider observed-pre) 0) (equal (s260-pin root observed-pre) 0)
           (equal (s260-pin divider observed-post) 0) (equal (s260-pin root observed-post) 0))))
  :hints (("Goal"
           :use (s03-the-work-observer-reads-both-engines-busy-bits-from-the-before-and-after-saved-states
                 (:instance stories260k-fit03-each-released-head-clock-frames-the-typed-idle-divider-and-root-registers
                            (engine :divider))
                 (:instance stories260k-fit03-each-released-head-clock-frames-the-typed-idle-divider-and-root-registers
                            (engine :root))
                 (:instance s03-a-typed-idle-head-engine-has-zero-saved-busy
                            (engine :divider) (regs (s03-iterative-engine-saved :divider prior)))
                 (:instance s03-a-typed-idle-head-engine-has-zero-saved-busy
                            (engine :root) (regs (s03-iterative-engine-saved :root prior))))
           :in-theory (union-theories '((:e member-equal) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
