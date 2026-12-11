(in-package "SV")
(include-book "source-head-state-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-instance"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-contact-next-state-projection (paths)
  (with-fast-alist *s03-head-composed-state-transition*
    (svexlist-rewrite-top (svexlist-subst (s03-work-low-equations paths) *s03-head-composed-state-transition*))))

(defund s03-contact-saved-state-check-p (paths)
  (let* ((low (s03-work-low-equations paths)) (vars (svexlist-vars low)))
    (and (s03-known-measured-paths-p paths *s03-work-probe-equations*)
         (equal (svarlist-fix vars) vars)
         (subsetp-equal vars (svarlist-fix (svex-alist-keys (car *s03-machine*))))
         (not (intersectp-equal vars (list* "rst_n" "uart_rx" *s03-fixed-config-keys*)))
         (s03-core-probe-miters-pass-p (s03-work-high-equations paths) (s03-contact-next-state-projection paths)))))

(local (defthmd s03-evaluate-contact-state-projection
  (equal (svexlist-eval (s03-contact-next-state-projection paths) env)
         (svexlist-eval (s03-work-low-equations paths) (svex-alist-eval *s03-head-composed-state-transition* env)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-contact-next-state-projection return-last
                                       svexlist-rewrite-top-correct svexlist-eval-of-svexlist-subst)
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

(defthmd s03-a-checked-contact-projection-reads-prior-and-next-saved-state
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre post) (s03-work-edge env))
       (low (s03-work-low-equations paths)))
    (implies (s03-contact-saved-state-check-p paths)
      (and (equal (s03-measured-paths paths pre) (svexlist-eval low prior))
           (equal (s03-measured-paths paths post) (svexlist-eval low next)))))
  :hints (("Goal"
           :use ((:instance s03-projecting-only-saved-delays-is-independent-of-the-service-pins-and-model
                            (xs (s03-work-low-equations paths)))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-work-high-equations-denote-the-expanded-post-probes
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-core-probe-miters-denote
                            (xs (s03-work-high-equations paths)) (ys (s03-contact-next-state-projection paths))
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-evaluate-contact-state-projection (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-head-composed-state-transition-denotes-the-next-source-state
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-contact-saved-state-check-p) (theory 'minimal-theory)))))
