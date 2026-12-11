(in-package "SV")
(include-book "source-slow-engines" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-saved-contact-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s03-one-engine-probe-paths (engine)
  (append (s260-engine-input-paths engine) (s260-engine-all-paths engine)
          (s260-engine-ready-path engine)))

(defconst *s03-iterative-probe-paths*
  (remove-duplicates-equal
    (append (s03-one-engine-probe-paths :root) (s03-one-engine-probe-paths :divider))))

(defun s03-compile-iterative-probes (state moddb aliases)
  (declare (xargs :mode :program :stobjs (state moddb aliases)))
  (b* (((mv source state) (vl::vl-load *s03-source-loadconfig*))
       ((mv err board & bad)
        (vl::vl-design->sv-design "stories260k_board" (vl::vl-loadresult->design source) (vl::make-vl-simpconfig)))
       ((when (or err (vl::vl-design->mods bad)))
        (mv (list :elaboration err) nil state moddb aliases))
       (name (cdr (assoc-equal "service" (module->insts *s03-boundary*))))
       ((unless (equal (cdr (assoc-equal name (design->modalist board))) *s03-service*))
        (mv :different-service nil state moddb aliases))
       ((mv err comb next constraints & & & moddb aliases)
        (svex-design-compile (change-design board :top name) :verbosep nil))
       ((when (or err constraints (not (equal next (car *s03-machine*)))))
        (mv (list :compile err constraints) nil state moddb aliases))
       ((mv err probes)
        (s03-source-probes *s03-iterative-probe-paths* (moddb-modname-get-index name moddb) moddb aliases))
       ((when err) (mv (list :probe err) nil state moddb aliases))
       (observed (hons-copy (with-fast-alist comb (svex-alist-compose probes comb))))
       ((unless (equal (svex-alist-keys observed) (s03-output-keys *s03-iterative-probe-paths*)))
        (mv :unexpected-probe-inventory nil state moddb aliases))
       ((mv root table & reversed) (s14-pack-object observed nil 0 nil))
       (- (fast-alist-free table))
       (entries (reverse reversed))
       ((unless (hons-equal observed (s14-unpack-object entries nil 0 root)))
        (mv :round-trip nil state moddb aliases)))
    (mv nil (list entries root) state moddb aliases)))

(defun s03-iterative-probe-event (state)
  (declare (xargs :mode :program :stobjs state))
  (with-local-stobj moddb
    (mv-let (err result state moddb)
      (with-local-stobj aliases
        (mv-let (err result state moddb aliases) (s03-compile-iterative-probes state moddb aliases)
          (mv err result state moddb)))
      (if err (er soft 's03-iterative-probe-event "Iterative engine probe preparation failed: ~x0" err)
        (value `(defconst *s03-iterative-probe-equations*
                  (s14-unpack-object ',(car result) nil 0 ',(cadr result))))))))

(make-event (s03-iterative-probe-event state))

(defund s03-iterative-low-equations (paths)
  (s03-compose-sampler-fields (s03-output-keys paths) *s03-iterative-probe-equations* *s03-low-clock*))

(defund s03-iterative-high-equations (paths)
  (s03-compose-sampler-fields (s03-output-keys paths) *s03-iterative-probe-equations*
                             (acons "clk" 1 *s03-service-low-state*)))

(defund s03-iterative-pre (paths env)
  (svexlist-eval (s03-iterative-low-equations paths) env))

(defund s03-iterative-post (paths env)
  (svexlist-eval (s03-iterative-high-equations paths) env))

(local (defthmd s03-iterative-probe-equations-denote-under-the-composed-clock-bindings
  (equal (svexlist-eval (s03-compose-sampler-fields keys *s03-iterative-probe-equations* bindings) env)
         (svexlist-eval (s03-lookup-equations keys *s03-iterative-probe-equations*)
                        (append (svex-alist-eval bindings env) env)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-compose-sampler-fields return-last svexlist-rewrite-top-correct
                                        svexlist-eval-of-svexlist-compose)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-iterative-low-clock-constant
  (equal (append (svex-alist-eval *s03-low-clock* env) env) (acons "clk" 0 env))
  :hints (("Goal" :in-theory (enable svex-alist-eval)))))

(local (defthmd s03-iterative-high-clock-constant
  (equal (svex-alist-eval (acons "clk" 1 updates) env)
         (acons "clk" 1 (svex-alist-eval updates env)))
  :hints (("Goal" :in-theory (enable svex-alist-eval svex-alist-eval-aux)))))

(local (defthmd s03-iterative-probe-clock-one-environment-is-the-actual-rising-environment
  (equal (append (svex-alist-eval (acons "clk" 1 *s03-service-low-state*) env) env)
         (s03-engine-rising-env env))
  :hints (("Goal"
           :use ((:instance s03-iterative-high-clock-constant (updates *s03-service-low-state*))
                 (:instance svex-alist-eval-of-svex-compose (x (car *s03-machine*)) (subst *s03-low-clock*))
                 s03-iterative-low-clock-constant)
           :in-theory (union-theories '(s03-engine-rising-env (:e svex-alist-compose)
                                        acons binary-append car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(defthmd s03-the-iterative-probes-observe-both-phases-of-the-exact-source-clock
  (implies (s03-known-measured-paths-p paths *s03-iterative-probe-equations*)
    (and (equal (s03-iterative-pre paths env)
                (s03-measured-paths paths (svex-alist-eval *s03-iterative-probe-equations*
                                                        (acons "clk" 0 env))))
         (equal (s03-iterative-post paths env)
                (s03-measured-paths paths (svex-alist-eval *s03-iterative-probe-equations*
                                                        (s03-engine-rising-env env))))))
  :hints (("Goal"
           :use ((:instance s03-measured-paths-denote (equations *s03-iterative-probe-equations*)
                            (env (acons "clk" 0 env)))
                 (:instance s03-measured-paths-denote (equations *s03-iterative-probe-equations*)
                            (env (s03-engine-rising-env env)))
                 (:instance s03-iterative-probe-equations-denote-under-the-composed-clock-bindings
                            (keys (s03-output-keys paths)) (bindings *s03-low-clock*))
                 (:instance s03-iterative-probe-equations-denote-under-the-composed-clock-bindings
                            (keys (s03-output-keys paths)) (bindings (acons "clk" 1 *s03-service-low-state*)))
                 s03-iterative-low-clock-constant
                 s03-iterative-probe-clock-one-environment-is-the-actual-rising-environment)
           :in-theory (union-theories '(s03-iterative-low-equations s03-iterative-high-equations
                                        s03-iterative-pre s03-iterative-post)
                                      (theory 'minimal-theory)))))
