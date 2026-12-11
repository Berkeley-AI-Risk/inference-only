(in-package "SV")
(include-book "source-pre-head-cache-observer-bus"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-flat-address"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "centaur/sv/svex/env-ops" :dir :system))
(local (include-book "centaur/sv/svtv/fsm" :dir :system))

(local (defconst *s03-cache-data-observer-equations*
  (append *s03-extra-core-effect-probe-equations* *s03-work-probe-equations*)))

(local (defund s03-observed-cache-plane-read-data-equations (prefix)
  (s03-compose-sampler-fields (s03-output-keys (s260-child-paths prefix '("DO")))
                              *s03-cache-data-observer-equations*
                              (acons "clk" 1 *s03-service-low-state*))))

(local (defund s03-the-checked-post-cache-data-contact-reads-the-new-register-p (prefix)
  (and (s03-known-measured-paths-p (s260-child-paths prefix '("DO")) *s03-cache-data-observer-equations*)
       (consp (cdr (s03-cache-plane-output-equations prefix)))
       (s03-composed-core-term-lists-match-p
        (s03-observed-cache-plane-read-data-equations prefix)
        (list (cadr (s03-cache-plane-output-equations prefix)))))))

(local (defun s03-the-post-cache-data-contact-inventory-is-checked-p (planes)
  (if (endp planes) t
    (and (s03-the-checked-post-cache-data-contact-reads-the-new-register-p (car planes))
         (s03-the-post-cache-data-contact-inventory-is-checked-p (cdr planes))))))

(local (defthmd s03-the-sixty-four-post-cache-data-contacts-agree-with-their-clocked-registers
  (s03-the-post-cache-data-contact-inventory-is-checked-p (s260-cache-planes))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-the-post-cache-data-contact-inventory-is-checked-p)
                                        (:e s260-cache-planes))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-each-listed-post-data-contact-has-a-checked-cache-register
  (implies (and (member-equal prefix planes) (s03-the-post-cache-data-contact-inventory-is-checked-p planes))
    (s03-the-checked-post-cache-data-contact-reads-the-new-register-p prefix))
  :hints (("Goal" :induct (s03-the-post-cache-data-contact-inventory-is-checked-p planes)
           :in-theory (e/d (s03-the-post-cache-data-contact-inventory-is-checked-p member-equal)
                            (s03-the-checked-post-cache-data-contact-reads-the-new-register-p))))))

(local (defthmd s03-the-cached-read-observer-post-environment-is-the-merged-rising-probe-evaluation
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv & observed-post) (s03-core-effect-probe-pair env pre post)))
    (equal observed-post (svex-alist-eval *s03-cache-data-observer-equations* (s03-engine-rising-env env))))
  :hints (("Goal"
           :use ((:instance svex-alist-eval-of-append
                            (a *s03-extra-core-effect-probe-equations*) (b *s03-work-probe-equations*)
                            (env (s03-engine-rising-env env))))
           :in-theory (union-theories '(s03-core-effect-probe-pair s03-work-edge mv-nth
                                        car-cons cdr-cons (:e zp) (:e binary-append))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-evaluating-a-clock-one-prefix-keeps-the-remaining-saved-state-evaluation
  (equal (svex-alist-eval (acons "clk" 1 updates) env)
         (acons "clk" 1 (svex-alist-eval updates env)))
  :hints (("Goal" :in-theory (enable svex-alist-eval svex-alist-eval-aux)))))

(local (defthmd s03-the-cache-data-observer-clock-zero-binding-evaluates-to-itself
  (equal (svex-alist-eval *s03-low-clock* env) *s03-low-clock*)
  :hints (("Goal" :in-theory (enable svex-alist-eval)))))

(local (defthmd s03-evaluating-the-cache-read-observer-clock-bindings-produces-the-actual-rising-environment
  (equal (append (svex-alist-eval (acons "clk" 1 *s03-service-low-state*) env) env)
         (s03-engine-rising-env env))
  :hints (("Goal"
           :use ((:instance s03-evaluating-a-clock-one-prefix-keeps-the-remaining-saved-state-evaluation
                            (updates *s03-service-low-state*))
                 s03-the-cache-data-observer-clock-zero-binding-evaluates-to-itself
                 (:instance svex-alist-eval-of-svex-compose (x (car *s03-machine*)) (subst *s03-low-clock*)))
           :in-theory (union-theories '(s03-engine-rising-env
                                        acons binary-append (:e svex-alist-compose)
                                        (:e equal) (:e consp) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-high-cache-observer-equations-are-evaluated-with-the-rising-bindings
  (equal (svexlist-eval (s03-compose-sampler-fields keys equations
                                                   (acons "clk" 1 *s03-service-low-state*)) env)
         (svexlist-eval (s03-lookup-equations keys equations) (s03-engine-rising-env env)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-compose-sampler-fields return-last svexlist-rewrite-top-correct
                                        svexlist-eval-of-svexlist-compose
                                        s03-evaluating-the-cache-read-observer-clock-bindings-produces-the-actual-rising-environment)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-second-cache-output-is-the-evaluation-of-its-second-equation
  (implies (consp (cdr equations))
    (equal (cadr (svexlist-eval equations env)) (svex-eval (cadr equations) env)))
  :hints (("Goal"
           :expand ((svexlist-eval equations env) (svexlist-eval (cdr equations) env))
           :in-theory (enable svexlist-eval car-cons cdr-cons)
           :do-not-induct t))))

(defthmd s03-each-measured-cache-data-output-is-the-new-saved-plane-register
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv & observed-post) (s03-core-effect-probe-pair env pre post))
       ((mv after & &) (s03-configured-source-edge prior pins (s260-source-configuration))))
    (implies (member-equal prefix (s260-cache-planes))
      (equal (s260-pin (append prefix "DO") observed-post)
             (cadr (s03-cache-plane-saved-words prefix after)))))
  :hints (("Goal"
           :use (s03-the-sixty-four-post-cache-data-contacts-agree-with-their-clocked-registers
                 (:instance s03-each-listed-post-data-contact-has-a-checked-cache-register (planes (s260-cache-planes)))
                 (:instance s03-the-cached-read-observer-post-environment-is-the-merged-rising-probe-evaluation
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s03-measured-paths-denote
                            (paths (s260-child-paths prefix '("DO"))) (equations *s03-cache-data-observer-equations*)
                            (env (s03-engine-rising-env (s03-source-edge-environment prior pins (s260-source-configuration)))))
                 (:instance s03-high-cache-observer-equations-are-evaluated-with-the-rising-bindings
                            (keys (s03-output-keys (s260-child-paths prefix '("DO"))))
                            (equations *s03-cache-data-observer-equations*)
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s03-composed-core-term-list-comparison-denotes-equal-four-state-values
                            (as (s03-observed-cache-plane-read-data-equations prefix))
                            (bs (list (cadr (s03-cache-plane-output-equations prefix))))
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance stories260k-fit03-cache-plane-memory-and-output-observe-the-old-and-new-saved-state
                            (common (s260-source-configuration)))
                 (:instance s03-the-second-cache-output-is-the-evaluation-of-its-second-equation
                            (equations (s03-cache-plane-output-equations prefix))
                            (env (s03-source-edge-environment prior pins (s260-source-configuration)))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-the-checked-post-cache-data-contact-reads-the-new-register-p
                                          s03-observed-cache-plane-read-data-equations s260-child-paths
                                          s03-measured-paths s260-pin svexlist-eval-of-cons svexlist-eval-nil
                                          nth (:e endp) (:e equal) (:e zp) (:e binary-+) (:e svar) car-cons cdr-cons cons-equal)
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
