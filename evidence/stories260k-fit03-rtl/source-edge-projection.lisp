(in-package "SV")
(include-book "source-sampler-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-configuration"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s03-measured-paths (paths observations)
  (if (endp paths) nil
    (cons (svex-env-lookup (make-svar :name (car paths)) observations)
          (s03-measured-paths (cdr paths) observations))))

(defun s03-known-measured-paths-p (paths equations)
  (if (endp paths) t
    (and (svex-lookup (make-svar :name (car paths)) equations)
         (s03-known-measured-paths-p (cdr paths) equations))))

(defthmd s03-measured-paths-denote
  (implies (s03-known-measured-paths-p paths equations)
           (equal (s03-measured-paths paths (svex-alist-eval equations env))
                  (svexlist-eval (s03-lookup-equations (s03-output-keys paths) equations) env)))
  :hints (("Goal" :induct (s03-measured-paths paths observations)
           :in-theory (enable svexlist-eval))))

(defun s03-engine-rising-env (env)
  (acons "clk" 1 (append (svex-alist-eval (car *s03-machine*) (acons "clk" 0 env)) env)))

(defun s03-source-edge (env)
  (let ((low-env (acons "clk" 0 env))
        (rise-env (s03-engine-rising-env env)))
    (mv (svex-alist-eval (car *s03-machine*) rise-env)
        (svex-alist-eval (cadr *s03-machine*) low-env)
        (svex-alist-eval (cadr *s03-machine*) rise-env))))

(local (defthm s03-eval-low-clock-substitution
  (equal (svex-alist-eval '(("clk" . 0)) env) '(("clk" . 0)))
  :hints (("Goal" :in-theory (enable svex-alist-eval)))))

(local (defthmd s03-eval-low-service-state
  (equal (svex-alist-eval *s03-service-low-state* env)
         (svex-alist-eval (car *s03-machine*) (acons "clk" 0 env)))
  :hints (("Goal" :use ((:instance svex-alist-eval-of-svex-compose
                               (x (car *s03-machine*)) (subst *s03-low-clock*)))
           :in-theory (union-theories
                       '(s03-eval-low-clock-substitution acons binary-append (:e svex-alist-compose))
                       (theory 'minimal-theory))))))

(local (defthm s03-eval-cons-high-clock
  (equal (svex-alist-eval (acons "clk" 1 updates) env)
         (acons "clk" 1 (svex-alist-eval updates env)))
  :hints (("Goal" :in-theory (enable svex-alist-eval svex-alist-eval-aux)))))

(local (defthmd s03-eval-high-service-substitution
  (equal (append (svex-alist-eval (acons "clk" 1 *s03-service-low-state*) env) env)
         (s03-engine-rising-env env))
  :hints (("Goal"
           :use (s03-eval-low-service-state
                 (:instance s03-eval-cons-high-clock (updates *s03-service-low-state*)))
           :in-theory (e/d (s03-engine-rising-env)
                          (s03-eval-cons-high-clock svex-alist-eval-of-svex-compose))))))

(defthmd s03-low-equations-denote-the-pre-edge-source-probes
  (implies (s03-known-measured-paths-p paths (cadr *s03-machine*))
    (equal (svexlist-eval (s03-service-low-equations paths) env)
           (s03-measured-paths paths (mv-nth 1 (s03-source-edge env)))))
  :hints (("Goal"
           :use ((:instance s03-measured-paths-denote (equations (cadr *s03-machine*))
                            (env (acons "clk" 0 env))))
           :in-theory (enable s03-service-low-equations s03-compose-sampler-fields
                              s03-source-edge))))

(defthmd s03-high-equations-denote-the-post-edge-source-probes
  (implies (s03-known-measured-paths-p paths (cadr *s03-machine*))
    (equal (svexlist-eval (s03-service-high-equations paths) env)
           (s03-measured-paths paths (mv-nth 2 (s03-source-edge env)))))
  :hints (("Goal"
           :use (s03-eval-high-service-substitution
                 (:instance s03-measured-paths-denote (equations (cadr *s03-machine*))
                            (env (s03-engine-rising-env env))))
           :in-theory (e/d (s03-service-high-equations s03-compose-sampler-fields s03-source-edge)
                           (s03-engine-rising-env)))))

(defun s03-source-edge-environment (prior pins common)
  (list* (cons "rst_n" (car pins)) (cons "uart_rx" (cadr pins))
         (append (s03-source-config common)
                 (svex-env-extract (svex-alist-keys (car *s03-machine*)) prior))))

(defun s03-configured-source-edge (prior pins common)
  (s03-source-edge (s03-source-edge-environment prior pins common)))

(defun s03-configured-source-history (prior pins common)
  (if (endp pins) nil
    (b* (((mv next pre post) (s03-configured-source-edge prior (car pins) common)))
      (cons (list pre post) (s03-configured-source-history next (cdr pins) common)))))

(defthm stories260k-fit03-configured-source-history-has-one-observation-per-pin-pair
  (equal (len (s03-configured-source-history prior pins common)) (len pins))
  :hints (("Goal" :induct (s03-configured-source-history prior pins common)
           :in-theory (disable s03-configured-source-edge)))
  :rule-classes nil)
