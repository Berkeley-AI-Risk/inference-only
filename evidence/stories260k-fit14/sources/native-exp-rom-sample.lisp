(in-package "SV")
(include-book "native-exp-rom-words" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(defund s14-native-exp-low-parameter-environment (rst rx prior)
  (cons '("core_clk" . 0) (s14-public-native-base rst rx prior)))

(local (defthmd s14-exp-hons-assoc-over-append
  (equal (hons-assoc-equal name (append a b))
         (or (hons-assoc-equal name a) (hons-assoc-equal name b)))
  :hints (("Goal" :induct (append a b)))))

(local (defthmd s14-exp-removed-param-has-the-prior-binding-or-is-absent
  (equal (hons-assoc-equal name (remove-assoc-equal omitted params))
         (and (not (equal name omitted)) (hons-assoc-equal name params)))
  :hints (("Goal" :induct (remove-assoc-equal omitted params)
    :in-theory (enable remove-assoc-equal hons-assoc-equal hons-equal)))))

(local (defthmd s14-exp-static-bindings-never-change-the-old-native-lookup
  (implies (and (not (hons-assoc-equal "core_clk" params))
                (not (hons-assoc-equal "service_rst_n" params))
                (not (hons-assoc-equal "uart_rx_d" params)))
    (let ((env (cons '("core_clk" . 0) (s14-public-base-env rst rx params prior))))
      (equal (svex-env-lookup name (append (remove-assoc-equal omitted params) env))
             (svex-env-lookup name env))))
  :hints (("Goal" :in-theory (enable s14-public-base-env svex-env-lookup hons-get
                      s14-exp-hons-assoc-over-append hons-assoc-equal hons-equal
                      s14-exp-removed-param-has-the-prior-binding-or-is-absent)
     :do-not-induct t))))

(local
 (defthmd s14-exp-fitted-static-environment-has-no-public-pin
   (and (not (hons-assoc-equal "core_clk" (cadddr (s14-machine-tables))))
        (not (hons-assoc-equal "service_rst_n" (cadddr (s14-machine-tables))))
        (not (hons-assoc-equal "uart_rx_d" (cadddr (s14-machine-tables)))))
   :hints (("Goal" :in-theory (union-theories '((:e s14-machine-tables) (:e hons-assoc-equal)
                   (:e car) (:e cdr)) (theory 'minimal-theory))))))

(local
 (defthmd s14-exp-static-specializing-keeps-the-whole-native-environment
   (let ((env (s14-native-exp-low-parameter-environment rst rx prior)))
     (svex-envs-similar (append (remove-assoc-equal omitted (cadddr (s14-machine-tables))) env) env))
   :hints (("Goal"
     :use (s14-exp-fitted-static-environment-has-no-public-pin
           (:instance s14-exp-static-bindings-never-change-the-old-native-lookup
               (params (cadddr (s14-machine-tables)))
               (name (svex-envs-similar-witness
                      (append (remove-assoc-equal omitted (cadddr (s14-machine-tables)))
                              (s14-native-exp-low-parameter-environment rst rx prior))
                      (s14-native-exp-low-parameter-environment rst rx prior)))))
     :in-theory (union-theories '(svex-envs-similar s14-native-exp-low-parameter-environment
                            s14-public-native-base) (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthm s14-exp-removed-param-list-is-an-environment
   (implies (svex-env-p params)
     (svex-env-p (remove-assoc-equal k params)))
   :hints (("Goal" :induct (remove-assoc-equal k params)
             :in-theory (enable svex-env-p remove-assoc-equal)))))

(defthmd s14-exp-normalized-native-equation-evaluates-the-actual-low-half-clock-term
  (let ((env (s14-native-exp-low-parameter-environment rst rx prior)))
    (equal (svex-eval (s14-fitted-exp-normalized-lane lane) env)
           (svex-eval (s14-fitted-exp-memory-input-term lane) env)))
  :hints (("Goal"
   :use (s14-public-static-params-are-an-env
         (:instance s14-exp-static-specializing-keeps-the-whole-native-environment
                        (omitted (s14-fitted-exp-image-key lane)))
         (:instance svex-eval-env-congruence
                (x (s14-fitted-exp-memory-input-term lane))
                (env (append (remove-assoc-equal (s14-fitted-exp-image-key lane)
                                                  (cadddr (s14-machine-tables)))
                             (s14-native-exp-low-parameter-environment rst rx prior)))
                (env2 (s14-native-exp-low-parameter-environment rst rx prior))))
   :in-theory (union-theories '(s14-fitted-exp-normalized-lane s14-fitted-exp-lane-constants
         svex-eval-of-svex-compose svex-rewrite-top-correct s14-eval-quoted-public-params
         s14-exp-removed-param-list-is-an-environment)
         (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
