(in-package "SV")
(include-book "source-head-service-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-saved-environment"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-head-saved-cursor-expressions* (s03-work-low-equations *s03-head-cursor-paths*))

(defund s03-head-saved-cursor (prior)
  (svexlist-eval *s03-head-saved-cursor-expressions* prior))

(defthmd s03-head-cursor-is-independent-of-the-pin-and-configuration-prefix
  (equal (s03-head-saved-cursor (s03-source-edge-environment prior pins common))
         (s03-head-saved-cursor prior))
  :hints (("Goal"
           :use ((:instance s03-projecting-only-saved-delays-is-independent-of-the-service-pins-and-model
                            (xs *s03-head-saved-cursor-expressions*)))
           :in-theory (union-theories '(s03-head-saved-cursor (:e svexlist-vars) (:e svarlist-fix)
                                       (:e subsetp-equal) (:e intersectp-equal) (:e svex-alist-keys) (:e cons))
                                      (theory 'minimal-theory)))))

(defconst *s03-head-cursor-rising-clock-bindings* (acons "clk" 1 *s03-service-low-state*))
(defconst *s03-head-composed-state-transition*
  (with-fast-alist *s03-head-cursor-rising-clock-bindings*
    (svex-alist-compose (car *s03-machine*) *s03-head-cursor-rising-clock-bindings*)))
(defconst *s03-head-cursor-from-new-state*
  (with-fast-alist *s03-head-composed-state-transition*
    (svexlist-rewrite-top (svexlist-subst *s03-head-saved-cursor-expressions* *s03-head-composed-state-transition*))))

(local (defthmd s03-head-high-contact-agrees-with-the-next-saved-state-expression
  (equal (svexlist-eval (s03-work-high-equations *s03-head-cursor-paths*) env)
         (svexlist-eval *s03-head-cursor-from-new-state* env))
  :hints (("Goal"
           :use ((:instance s03-four-state-list-equal-denotes
                            (xs (s03-work-high-equations *s03-head-cursor-paths*))
                            (ys *s03-head-cursor-from-new-state*)))
           :in-theory (union-theories '((:e s03-work-high-equations) (:e s03-four-state-list-equal-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-head-evaluate-high-clock-binding
  (equal (svex-alist-eval (acons "clk" 1 updates) env)
         (acons "clk" 1 (svex-alist-eval updates env)))
  :hints (("Goal" :in-theory (enable svex-alist-eval svex-alist-eval-aux)))))

(local (defthmd s03-head-evaluate-low-clock-binding
  (equal (svex-alist-eval *s03-low-clock* env) '(("clk" . 0)))
  :hints (("Goal" :in-theory (enable svex-alist-eval)))))

(local (defthmd s03-head-state-clock-one-has-the-compiled-low-state
  (equal (append (svex-alist-eval *s03-head-cursor-rising-clock-bindings* env) env)
         (s03-engine-rising-env env))
  :hints (("Goal"
           :use ((:instance s03-head-evaluate-high-clock-binding (updates *s03-service-low-state*))
                 s03-head-evaluate-low-clock-binding
                 (:instance svex-alist-eval-of-svex-compose (x (car *s03-machine*)) (subst *s03-low-clock*)))
           :in-theory (union-theories '(s03-engine-rising-env (:e svex-alist-compose) acons binary-append
                                       car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-head-composed-state-transition-denotes-the-next-source-state
  (equal (svex-alist-eval *s03-head-composed-state-transition* env) (mv-nth 0 (s03-work-edge env)))
  :hints (("Goal"
           :use (s03-head-state-clock-one-has-the-compiled-low-state
                 (:instance svex-alist-eval-of-svex-compose
                            (x (car *s03-machine*)) (subst *s03-head-cursor-rising-clock-bindings*)))
           :in-theory (union-theories '(s03-work-edge (:e svex-alist-compose) car-cons cdr-cons mv-nth (:e zp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-evaluate-head-saved-cursor-substitution
  (equal (svexlist-eval (svexlist-rewrite-top (svexlist-subst expressions bindings)) env)
         (svexlist-eval expressions (svex-alist-eval bindings env)))
  :hints (("Goal"
           :in-theory (union-theories '(svexlist-rewrite-top-correct svexlist-eval-of-svexlist-subst)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-observed-head-cursor-reads-the-saved-state-before-and-after-the-edge
  (b* (((mv next pre post) (s03-work-edge
                              (s03-source-edge-environment prior pins common))))
    (and (equal (s03-measured-paths *s03-head-cursor-paths* pre) (s03-head-saved-cursor prior))
         (equal (s03-measured-paths *s03-head-cursor-paths* post) (s03-head-saved-cursor next))))
  :hints (("Goal"
           :use (s03-head-cursor-is-independent-of-the-pin-and-configuration-prefix
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (paths *s03-head-cursor-paths*) (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-work-high-equations-denote-the-expanded-post-probes
                            (paths *s03-head-cursor-paths*) (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-head-high-contact-agrees-with-the-next-saved-state-expression
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-head-composed-state-transition-denotes-the-next-source-state
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-evaluate-head-saved-cursor-substitution
                            (expressions *s03-head-saved-cursor-expressions*) (bindings *s03-head-composed-state-transition*)
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-head-saved-cursor (:e s03-work-low-equations) (:e s03-known-measured-paths-p)
                                       (:e svexlist-rewrite-top) (:e svexlist-subst))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
