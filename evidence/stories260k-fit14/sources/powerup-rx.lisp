(in-package "SV")
(include-book "native-asserted-reset" :dir :fit14-accepted :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-public-composition" :dir :fit14-accepted :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(defconst *s14-pu-rx-delay* (list (make-svar :name "uart_rx_d" :delay 1)))
(defun s14-pu-values (level rst rx params)
  (list* (cons "core_clk" level) (cons "service_rst_n" rst) (cons "uart_rx_d" rx) params))
(defun s14-pu-specialize (eqs level rst rx params)
  (svex-alist-rewrite-fixpoint
    (svex-alist-compose eqs (s14-public-quote-env (s14-pu-values level rst rx params)))))
(defund s14-pu-phase-eqs (pre level rst rx)
  (let ((tables (s14-machine-tables)))
    (s14-pu-specialize (if pre (cadr tables) (car tables)) level rst rx (cadddr tables))))
(local (defthm s14-pu-typed-inputs
  (implies (and (bitp level) (bitp rst) (bitp rx) (svex-env-p params))
           (svex-env-p (s14-pu-values level rst rx params)))
  :hints (("Goal" :in-theory (enable s14-pu-values svex-env-p)))))
(local (defthm s14-pu-typed-params
  (svex-env-p (cadddr (s14-machine-tables)))
  :hints (("Goal" :in-theory (union-theories '((:e s14-machine-tables) (:e svex-env-p)
                                             (:e car) (:e cdr)) (theory 'minimal-theory))))))
(local (defthm s14-pu-eval-specialize
  (implies (and (bitp level) (bitp rst) (bitp rx) (svex-env-p params))
     (equal (svex-alist-eval (s14-pu-specialize eqs level rst rx params) prior)
            (svex-alist-eval eqs (append (s14-pu-values level rst rx params) prior))))
  :hints (("Goal" :in-theory (e/d (s14-pu-specialize) (s14-pu-values svex-alist-eval))))))
(local (defthm s14-pu-append-pins
  (equal (append (s14-pu-values level rst rx params) prior)
         (list* (cons "core_clk" level) (cons "service_rst_n" rst) (cons "uart_rx_d" rx) (append params prior)))
  :hints (("Goal" :in-theory (enable s14-pu-values)))))
(local (defthmd s14-pu-phase-state
  (implies (and (bitp level) (bitp rst) (bitp rx))
    (equal (car (s14-native-half-clock prior level rst rx postp))
           (svex-alist-eval (s14-pu-phase-eqs nil level rst rx) prior)))
  :hints (("Goal" :do-not '(preprocess) :in-theory (union-theories '(s14-native-half-clock s14-pu-phase-eqs s14-pu-eval-specialize s14-pu-typed-params s14-pu-append-pins car-cons cdr-cons (:e bitp)) (theory 'minimal-theory))))))
(local (defthmd s14-pu-phase-pre
  (implies (and (bitp rst) (bitp rx))
    (equal (cadr (s14-native-half-clock prior 0 rst rx nil))
           (svex-alist-eval (s14-pu-phase-eqs t 0 rst rx) prior)))
  :hints (("Goal" :do-not '(preprocess) :in-theory (union-theories '(s14-native-half-clock s14-pu-phase-eqs s14-pu-eval-specialize s14-pu-typed-params s14-pu-append-pins car-cons cdr-cons (:e bitp)) (theory 'minimal-theory))))))
(local (defthm s14-pu-eval-with-key-removed
  (equal (svex-env-removekeys keys (svex-alist-eval eqs prior))
         (svex-alist-eval (svex-alist-removekeys keys eqs) prior))
  :hints (("Goal" :induct (svex-alist-eval eqs prior)
          :in-theory (enable svex-env-removekeys svex-alist-removekeys svex-alist-eval)))))
(defund s14-pu-rest (level rx)
  (svex-alist-removekeys *s14-pu-rx-delay* (s14-pu-phase-eqs nil level 0 rx)))
; Compare the actual compiled driver for every retained key at both phases.
(local (defthmd s14-pu-reset-cofactors
  (implies (and (bitp level) (bitp rx))
    (and (equal (s14-pu-rest level rx) (s14-pu-rest level 1))
         (not (intersectp-equal *s14-pu-rx-delay* (svex-alist-vars (s14-pu-rest level 1))))))
  :hints (("Goal" :in-theory (union-theories '(bitp (:e s14-pu-rest) (:e svex-alist-vars)
                                (:e intersectp-equal)) (theory 'minimal-theory))))))
(local (defthmd s14-pu-low-has-no-old-rx
  (implies (and (bitp rst) (bitp rx))
    (and (not (intersectp-equal *s14-pu-rx-delay* (svex-alist-vars (s14-pu-phase-eqs nil 0 rst rx))))
         (not (intersectp-equal *s14-pu-rx-delay* (svex-alist-vars (s14-pu-phase-eqs t 0 rst rx))))))
  :hints (("Goal" :in-theory (union-theories '(bitp (:e s14-pu-phase-eqs) (:e svex-alist-vars)
                                 (:e intersectp-equal)) (theory 'minimal-theory))))))
(local (defthmd s14-pu-reset-preserves-agreement
  (implies (and (bitp level) (bitp rx) (svex-envs-agree-except *s14-pu-rx-delay* a b))
    (svex-envs-agree-except *s14-pu-rx-delay*
      (car (s14-native-half-clock a level 0 rx postp)) (car (s14-native-half-clock b level 0 1 postp))))
  :hints (("Goal" :use (s14-pu-reset-cofactors
      (:instance svex-envs-agree-except-when-removekeys-similar (vars *s14-pu-rx-delay*)
          (x (car (s14-native-half-clock a level 0 rx postp))) (y (car (s14-native-half-clock b level 0 1 postp))))
      (:instance svex-alist-eval-when-agree-except-non-intersecting (vars *s14-pu-rx-delay*)
          (env1 a) (env2 b) (x (s14-pu-rest level 1))))
    :in-theory (union-theories '(s14-pu-phase-state s14-pu-eval-with-key-removed
                     (:e bitp) (:e svarlist-fix)
                     (:definition s14-pu-rest)) (theory 'minimal-theory))))))
(defthmd s14-pu-reset-rx-only-changes-the-delay
  (implies (bitp rx)
    (svex-envs-agree-except *s14-pu-rx-delay*
      (car (s14-native-observed-rise prior (list 0 rx)))
      (car (s14-native-observed-rise prior '(0 1)))))
  :hints (("Goal" :use ((:instance s14-pu-reset-preserves-agreement (level 0) (postp nil) (a prior) (b prior))
                    (:instance s14-pu-reset-preserves-agreement (level 1) (postp t)
                      (a (car (s14-native-half-clock prior 0 0 rx nil)))
                      (b (car (s14-native-half-clock prior 0 0 1 nil)))))
          :in-theory (union-theories '(s14-native-observed-rise s14-half-clock-has-pair-shape svex-envs-agree-except-refl car-cons cdr-cons
             mv-nth (:e mv-nth) (:e zp) (:e bitp) (:e car) (:e cdr)) (theory 'minimal-theory)))))
(local (defthmd s14-pu-next-low-identical
  (implies (and (bitp rst) (bitp rx) (svex-envs-agree-except *s14-pu-rx-delay* a b))
    (and (equal (car (s14-native-half-clock a 0 rst rx nil)) (car (s14-native-half-clock b 0 rst rx nil)))
         (equal (cadr (s14-native-half-clock a 0 rst rx nil)) (cadr (s14-native-half-clock b 0 rst rx nil)))))
  :hints (("Goal" :use (s14-pu-low-has-no-old-rx
        (:instance svex-alist-eval-when-agree-except-non-intersecting (vars *s14-pu-rx-delay*)
          (env1 a) (env2 b) (x (s14-pu-phase-eqs nil 0 rst rx)))
        (:instance svex-alist-eval-when-agree-except-non-intersecting (vars *s14-pu-rx-delay*)
          (env1 a) (env2 b) (x (s14-pu-phase-eqs t 0 rst rx))))
      :in-theory (union-theories '(s14-pu-phase-state s14-pu-phase-pre (:e bitp) (:e svarlist-fix))
                                 (theory 'minimal-theory))))))
(defthmd s14-pu-next-rise-identical
  (implies (and (bitp (car pins)) (bitp (cadr pins)) (svex-envs-agree-except *s14-pu-rx-delay* a b))
    (equal (s14-native-observed-rise a pins) (s14-native-observed-rise b pins)))
  :hints (("Goal" :use ((:instance s14-pu-next-low-identical (rst (car pins)) (rx (cadr pins))))
           :in-theory (union-theories '(s14-native-observed-rise s14-half-clock-has-pair-shape
                             mv-nth (:e mv-nth) (:e zp) car-cons cdr-cons)
                            (theory 'minimal-theory)))))
