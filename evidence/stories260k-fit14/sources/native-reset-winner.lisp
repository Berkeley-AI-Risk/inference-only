(in-package "SV")
(include-book "native-public-fields" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-reset-state" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(defund s14-winner-reset-form ()
  (svex-rewrite-top
   (svex-compose (s14-public-register-form "winner") '(("service_rst_n" . 0)))))

(assert-event
 (equal (s14-winner-reset-form)
        (s14-public-limit-term 9 (svex-var (s14-public-register-key "winner")))))

(local
 (defthm s14-duplicate-zero-reset-keeps-each-lookup
  (equal (svex-env-lookup key (list* '("service_rst_n" . 0)
                                     '("service_rst_n" . 0) tail))
         (svex-env-lookup key (cons '("service_rst_n" . 0) tail)))
  :hints (("Goal" :in-theory (enable svex-env-lookup)))))

(local
 (defthmd s14-duplicate-zero-reset-agrees-on-all-demanded-variables
   (svex-envs-agree vars (list* '("service_rst_n" . 0) '("service_rst_n" . 0) tail)
                    (cons '("service_rst_n" . 0) tail))
   :hints (("Goal" :induct (len vars)
     :in-theory (enable len svex-envs-agree)))))

(local
 (defthmd s14-zero-reset-substitution-evaluates-the-original-physical-equation
   (let ((env (s14-public-native-base 0 rx prior)))
     (equal (svex-eval (svex-rewrite-top (svex-compose term '(("service_rst_n" . 0)))) env)
            (svex-eval term env)))
   :hints (("Goal"
     :use ((:instance s14-duplicate-zero-reset-agrees-on-all-demanded-variables
                (vars (svex-vars term))
                (tail (cons (cons "uart_rx_d" rx)
                             (append (cadddr (s14-machine-tables)) prior)))))
     :in-theory (union-theories '(svex-eval-when-envs-agree svex-rewrite-top-correct
        svex-eval-of-svex-compose s14-public-native-base s14-public-base-env
        svex-alist-eval svex-eval-of-quoted binary-append
        (:e svar-p) (:e svex-kind) (:e svex-quote->val)
        car-cons cdr-cons)
      (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-winner-prior-lookup-ignores-the-two-sampled-pins
   (implies (and (not (equal (svar-fix key) "service_rst_n"))
                 (not (equal (svar-fix key) "uart_rx_d")))
      (equal (svex-env-lookup key (list* '("service_rst_n" . 0) (cons "uart_rx_d" rx) tail))
             (svex-env-lookup key tail)))
   :hints (("Goal" :in-theory (enable svex-env-lookup)
            :do-not-induct t))))

(local
 (defthmd s14-winner-old-lookup-is-from-the-native-prior
   (equal (svex-env-lookup (s14-public-register-key "winner") (s14-public-native-base 0 rx prior))
          (svex-env-lookup (s14-public-register-key "winner") prior))
   :hints (("Goal" :in-theory
     (union-theories '(s14-public-native-base s14-public-base-env
          s14-winner-prior-lookup-ignores-the-two-sampled-pins svex-env-lookup-of-append
          (:e s14-public-register-key) (:e svar-fix) (:e s14-machine-tables)
          (:e svar-p) (:e equal) (:e svex-env-boundp) (:e car) (:e cdr) car-cons cdr-cons)
      (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-winner-reset-form-evaluates-the-nine-prior-bits
   (equal (svex-eval (s14-winner-reset-form) env)
          (4vec-concat 9 (svex-env-lookup (s14-public-register-key "winner") env) 0))
   :hints (("Goal" :in-theory
     (e/d ((:e s14-winner-reset-form) (:e s14-public-register-key)
           svex-eval svexlist-eval svex-apply)
          (svex-env-lookup 4vec-concat))
     :do-not-induct t))))

(defthmd s14-qualified-reset-retains-the-nine-physical-winner-bits
  (implies (bitp rx)
    (equal (svex-env-lookup (s14-public-register-key "winner")
                            (s14-reset-state-actual prior rx))
           (4vec-concat 9 (svex-env-lookup (s14-public-register-key "winner") prior) 0)))
  :hints (("Goal"
    :use ((:instance s14-public-fitted-register-on-the-real-rising-edge (name "winner") (rst 0))
          (:instance s14-zero-reset-substitution-evaluates-the-original-physical-equation
                     (term (s14-public-register-form "winner")))
          (:instance s14-winner-reset-form-evaluates-the-nine-prior-bits
                     (env (s14-public-native-base 0 rx prior)))
          s14-winner-old-lookup-is-from-the-native-prior)
    :in-theory (union-theories '(s14-winner-reset-form s14-reset-state-actual
                  s14-public-native-high (:e bitp))
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
