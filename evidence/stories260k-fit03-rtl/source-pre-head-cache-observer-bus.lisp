(in-package "SV")
(include-book "source-pre-head-cache-plane-wiring"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-core-observer-probes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "centaur/sv/svex/env-ops" :dir :system))

(local (defconst *s03-core-observer-pre-equations*
  (append *s03-extra-core-effect-probe-equations* *s03-work-probe-equations*)))

(defund s03-cache-plane-observed-bus-paths (prefix)
  (s260-child-paths prefix '("CEA" "CEB" "ADA" "ADB" "DI" "DO")))

(local (defund s03-cache-plane-observer-bus-equations (prefix)
  (s03-compose-sampler-fields (s03-output-keys (s03-cache-plane-observed-bus-paths prefix))
                              *s03-core-observer-pre-equations* *s03-low-clock*)))

(local (defund s03-observer-and-cache-bus-have-the-same-checked-probes-p (prefix)
  (and (s03-known-measured-paths-p (s03-cache-plane-observed-bus-paths prefix) *s03-core-observer-pre-equations*)
       (s03-composed-core-term-lists-match-p (s03-cache-plane-observer-bus-equations prefix)
                                            (s03-cache-plane-bus-output-equations prefix)))))

(local (defun s03-check-the-cache-observer-bus-inventory-p (prefixes)
  (if (endp prefixes) t
    (and (s03-observer-and-cache-bus-have-the-same-checked-probes-p (car prefixes))
         (s03-check-the-cache-observer-bus-inventory-p (cdr prefixes))))))

(local (defthmd s03-all-sixty-four-cache-planes-use-the-same-physical-probes-as-the-core-observer
  (s03-check-the-cache-observer-bus-inventory-p (s260-cache-planes))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-check-the-cache-observer-bus-inventory-p) (:e s260-cache-planes))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-checking-the-cache-observer-bus-inventory-covers-every-listed-plane
  (implies (and (member-equal prefix prefixes) (s03-check-the-cache-observer-bus-inventory-p prefixes))
    (s03-observer-and-cache-bus-have-the-same-checked-probes-p prefix))
  :hints (("Goal"
           :induct (s03-check-the-cache-observer-bus-inventory-p prefixes)
           :in-theory (union-theories '(s03-check-the-cache-observer-bus-inventory-p member-equal endp)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-evaluating-the-cache-observer-clock-substitution-binding-gives-clock-zero
  (equal (svex-alist-eval *s03-low-clock* env) *s03-low-clock*)
  :hints (("Goal" :in-theory (enable svex-alist-eval)))))

(local (defthmd s03-clock-zero-core-observer-equations-denote-the-ports-at-the-low-clock
  (equal (svexlist-eval (s03-compose-sampler-fields keys equations *s03-low-clock*) env)
         (svexlist-eval (s03-lookup-equations keys equations) (acons "clk" 0 env)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-compose-sampler-fields return-last svexlist-rewrite-top-correct
                                        svexlist-eval-of-svexlist-compose acons binary-append
                                        s03-evaluating-the-cache-observer-clock-substitution-binding-gives-clock-zero)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-pre-edge-observer-evaluates-the-merged-equations-with-the-low-clock
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post)))
    (equal observed-pre (svex-alist-eval *s03-core-observer-pre-equations* (acons "clk" 0 env))))
  :hints (("Goal"
           :use ((:instance svex-alist-eval-of-append
                            (a *s03-extra-core-effect-probe-equations*) (b *s03-work-probe-equations*)
                            (env (acons "clk" 0 env))))
           :in-theory (union-theories '(s03-work-edge s03-core-effect-probe-pair
                                        mv-nth car-cons cdr-cons (:e zp) (:e binary-append))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-port-vector-uses-the-same-measurement-as-the-clock-projection
  (equal (s260-port-values paths sample) (s03-measured-paths paths sample))
  :hints (("Goal" :induct (len paths)
           :in-theory (e/d (s260-port-values s03-measured-paths len)
                           (svex-env-lookup))))))

(defthmd s03-the-cache-plane-observer-reads-the-certified-primitive-bus-words
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post)))
    (implies (member-equal prefix (s260-cache-planes))
      (equal (s260-port-values (s03-cache-plane-observed-bus-paths prefix) observed-pre)
             (svexlist-eval (s03-cache-plane-bus-output-equations prefix) env))))
  :hints (("Goal"
           :use (s03-all-sixty-four-cache-planes-use-the-same-physical-probes-as-the-core-observer
                 (:instance s03-checking-the-cache-observer-bus-inventory-covers-every-listed-plane
                            (prefixes (s260-cache-planes)))
                 s03-the-pre-edge-observer-evaluates-the-merged-equations-with-the-low-clock
                 (:instance s03-measured-paths-denote
                            (paths (s03-cache-plane-observed-bus-paths prefix)) (equations *s03-core-observer-pre-equations*)
                            (env (acons "clk" 0 env)))
                 (:instance s03-clock-zero-core-observer-equations-denote-the-ports-at-the-low-clock
                            (keys (s03-output-keys (s03-cache-plane-observed-bus-paths prefix)))
                            (equations *s03-core-observer-pre-equations*))
                 (:instance s03-composed-core-term-list-comparison-denotes-equal-four-state-values
                            (as (s03-cache-plane-observer-bus-equations prefix))
                            (bs (s03-cache-plane-bus-output-equations prefix))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-observer-and-cache-bus-have-the-same-checked-probes-p
                                          s03-cache-plane-observer-bus-equations
                                          s03-the-port-vector-uses-the-same-measurement-as-the-clock-projection)
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
