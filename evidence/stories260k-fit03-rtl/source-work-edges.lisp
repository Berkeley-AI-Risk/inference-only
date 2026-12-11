(in-package "SV")
(include-book "source-work-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s03-work-low-equations (paths)
  (s03-compose-sampler-fields (s03-output-keys paths) *s03-work-probe-equations* *s03-low-clock*))

(defun s03-work-high-equations (paths)
  (s03-compose-sampler-fields (s03-output-keys paths) *s03-work-probe-equations*
                             (acons "clk" 1 *s03-service-low-state*)))

(defun s03-work-edge (env)
  (let ((low-env (acons "clk" 0 env))
        (rise-env (s03-engine-rising-env env)))
    (mv (svex-alist-eval (car *s03-machine*) rise-env)
        (svex-alist-eval *s03-work-probe-equations* low-env)
        (svex-alist-eval *s03-work-probe-equations* rise-env))))

(defthmd s03-work-projection-preserves-the-source-state
  (equal (mv-nth 0 (s03-work-edge env)) (mv-nth 0 (s03-source-edge env)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-work-edge s03-source-edge mv-nth (:e zp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s03-work-observations-agree-with-existing-source-contacts
  (equal (svex-env-extract (svex-alist-keys (cadr *s03-machine*))
                           (svex-alist-eval *s03-work-probe-equations* env))
         (svex-alist-eval (cadr *s03-machine*) env))
  :hints (("Goal"
           :use (stories260k-fit03-the-expanded-observer-includes-the-certified-source-probes
                 (:instance svex-alist-eval-of-svex-alist-extract
                            (keys (svex-alist-keys (cadr *s03-machine*)))
                            (alist *s03-work-probe-equations*)))
           :in-theory (union-theories '((:e svex-alist-keys) (:e svex-alist-extract))
                                      (theory 'minimal-theory)))))

(local (defthmd s03-evaluate-selected-work-equations
  (equal (svexlist-eval (s03-compose-sampler-fields keys equations bindings) env)
         (svexlist-eval (s03-lookup-equations keys equations)
                        (append (svex-alist-eval bindings env) env)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-compose-sampler-fields return-last svexlist-rewrite-top-correct
                                       svexlist-eval-of-svexlist-compose)
                                      (theory 'minimal-theory))))))

(local (defthm s03-eval-work-low-clock
  (equal (svex-alist-eval *s03-low-clock* env) '(("clk" . 0)))
  :hints (("Goal" :in-theory (enable svex-alist-eval)))))

(defthmd s03-work-low-equations-denote-the-expanded-pre-probes
  (implies (s03-known-measured-paths-p paths *s03-work-probe-equations*)
    (equal (svexlist-eval (s03-work-low-equations paths) env)
           (s03-measured-paths paths (mv-nth 1 (s03-work-edge env)))))
  :hints (("Goal"
           :use ((:instance s03-measured-paths-denote (equations *s03-work-probe-equations*)
                            (env (acons "clk" 0 env)))
                 (:instance s03-evaluate-selected-work-equations
                            (keys (s03-output-keys paths)) (equations *s03-work-probe-equations*)
                            (bindings *s03-low-clock*)))
           :in-theory (union-theories '(s03-work-low-equations s03-work-edge s03-eval-work-low-clock
                                       acons binary-append mv-nth (:e zp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(local (defthmd s03-eval-work-clock-one-prefix
  (equal (svex-alist-eval (acons "clk" 1 updates) env)
         (acons "clk" 1 (svex-alist-eval updates env)))
  :hints (("Goal" :in-theory (enable svex-alist-eval svex-alist-eval-aux)))))

(local (defthmd s03-eval-work-rising-clock
  (equal (append (svex-alist-eval (acons "clk" 1 (svex-alist-compose updates *s03-low-clock*)) env) env)
         (acons "clk" 1 (append (svex-alist-eval updates (acons "clk" 0 env)) env)))
  :hints (("Goal"
           :use ((:instance s03-eval-work-clock-one-prefix (updates (svex-alist-compose updates *s03-low-clock*))))
           :in-theory (e/d (s03-eval-work-low-clock svex-alist-eval-of-svex-compose)
                           (s03-eval-work-clock-one-prefix))))))

(defthmd s03-work-high-equations-denote-the-expanded-post-probes
  (implies (s03-known-measured-paths-p paths *s03-work-probe-equations*)
    (equal (svexlist-eval (s03-work-high-equations paths) env)
           (s03-measured-paths paths (mv-nth 2 (s03-work-edge env)))))
  :hints (("Goal"
           :use ((:instance s03-measured-paths-denote (equations *s03-work-probe-equations*)
                            (env (s03-engine-rising-env env)))
                 (:instance s03-evaluate-selected-work-equations
                            (keys (s03-output-keys paths)) (equations *s03-work-probe-equations*)
                            (bindings (acons "clk" 1 *s03-service-low-state*)))
                 (:instance s03-eval-work-rising-clock (updates (car *s03-machine*))))
           :in-theory (union-theories '(s03-work-high-equations s03-work-edge s03-engine-rising-env
                                       (:e acons) (:e svex-alist-compose) mv-nth (:e zp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defun s03-trained-work-edge (prior pins)
  (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration))))
