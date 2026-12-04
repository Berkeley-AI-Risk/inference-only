(in-package "SV")
(include-book "native-cursor-status-sample" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (acl2::set-slow-alist-action nil))

(defund s14-endpoint-reset-form ()
  (svex-rewrite-top
   (svex-compose (s14-public-register-form '("core" . "endpoint_select_q")) '(("service_rst_n" . 0)))))

(assert-event
 (equal (s14-endpoint-reset-form)
        (s14-public-limit-term 1 (svex-var (s14-public-register-key '("core" . "endpoint_select_q"))))))

(local
 (defthm s14-endpoint-duplicate-zero-reset-keeps-each-lookup
  (equal (svex-env-lookup key (list* '("service_rst_n" . 0)
                                     '("service_rst_n" . 0) tail))
         (svex-env-lookup key (cons '("service_rst_n" . 0) tail)))
  :hints (("Goal" :in-theory (enable svex-env-lookup)))))

(local
 (defthmd s14-endpoint-duplicate-zero-reset-agrees-on-all-demanded-variables
   (svex-envs-agree vars (list* '("service_rst_n" . 0) '("service_rst_n" . 0) tail)
                    (cons '("service_rst_n" . 0) tail))
   :hints (("Goal" :induct (len vars)
     :in-theory (enable len svex-envs-agree)))))

(local
 (defthmd s14-endpoint-zero-reset-substitution-evaluates-the-original-physical-equation
   (let ((env (s14-public-native-base 0 rx prior)))
     (equal (svex-eval (svex-rewrite-top (svex-compose term '(("service_rst_n" . 0)))) env)
            (svex-eval term env)))
   :hints (("Goal"
     :use ((:instance s14-endpoint-duplicate-zero-reset-agrees-on-all-demanded-variables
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
 (defthmd s14-endpoint-prior-lookup-ignores-the-two-sampled-pins
   (implies (and (not (equal (svar-fix key) "service_rst_n"))
                 (not (equal (svar-fix key) "uart_rx_d")))
      (equal (svex-env-lookup key (list* '("service_rst_n" . 0) (cons "uart_rx_d" rx) tail))
             (svex-env-lookup key tail)))
   :hints (("Goal" :in-theory (enable svex-env-lookup)
            :do-not-induct t))))

(local
 (defthmd s14-endpoint-old-lookup-is-from-the-native-prior
   (equal (svex-env-lookup (s14-public-register-key '("core" . "endpoint_select_q")) (s14-public-native-base 0 rx prior))
          (svex-env-lookup (s14-public-register-key '("core" . "endpoint_select_q")) prior))
   :hints (("Goal" :in-theory
     (union-theories '(s14-public-native-base s14-public-base-env
          s14-endpoint-prior-lookup-ignores-the-two-sampled-pins svex-env-lookup-of-append
          (:e s14-public-register-key) (:e svar-fix) (:e s14-machine-tables)
          (:e svar-p) (:e equal) (:e svex-env-boundp) (:e car) (:e cdr) car-cons cdr-cons)
      (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-endpoint-reset-form-evaluates-the-prior-bit
   (equal (svex-eval (s14-endpoint-reset-form) env)
          (4vec-concat 1 (svex-env-lookup (s14-public-register-key '("core" . "endpoint_select_q")) env) 0))
   :hints (("Goal" :in-theory
     (e/d ((:e s14-endpoint-reset-form) (:e s14-public-register-key)
           svex-eval svexlist-eval svex-apply)
          (svex-env-lookup 4vec-concat))
     :do-not-induct t))))

(defthmd s14-qualified-reset-retains-the-physical-exp-endpoint-bit
  (implies (bitp rx)
    (equal (svex-env-lookup (s14-public-register-key '("core" . "endpoint_select_q"))
                            (s14-reset-state-actual prior rx))
           (4vec-concat 1 (svex-env-lookup (s14-public-register-key '("core" . "endpoint_select_q")) prior) 0)))
  :hints (("Goal"
    :use ((:instance s14-public-fitted-register-on-the-real-rising-edge (name '("core" . "endpoint_select_q")) (rst 0))
          (:instance s14-endpoint-zero-reset-substitution-evaluates-the-original-physical-equation
                     (term (s14-public-register-form '("core" . "endpoint_select_q"))))
          (:instance s14-endpoint-reset-form-evaluates-the-prior-bit
                     (env (s14-public-native-base 0 rx prior)))
          s14-endpoint-old-lookup-is-from-the-native-prior)
    :in-theory (union-theories '(s14-endpoint-reset-form s14-reset-state-actual
                  s14-public-native-high (:e bitp))
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
(local
 (defthmd s14-known-low-bit-is-known-after-truncation
   (implies (4vec-boolmaskp word 1)
     (4vec-boolmaskp (4vec-concat 1 word 0) 1))
   :hints (("Goal"
          :in-theory (enable 4vec-boolmaskp 4vec-concat 4vec 4vec->lower 4vec->upper
                    2vec-p 2vec->val))
          (bitops::logbitp-reasoning))))

(defthmd s14-cursor-status-is-known-after-reset-with-a-known-old-endpoint
  (implies (and (bitp rx)
                (4vec-boolmaskp
                  (svex-env-lookup (s14-public-register-key '("core" . "endpoint_select_q")) prior) 1))
    (s14-native-cursor-status-state-known (s14-reset-state-actual prior rx)))
  :hints (("Goal"
     :use (s14-qualified-reset-retains-the-physical-exp-endpoint-bit
           s14-twenty-four-extra-fitted-status-bits-are-known-after-every-reset
           (:instance s14-known-low-bit-is-known-after-truncation
             (word (svex-env-lookup (s14-public-register-key '("core" . "endpoint_select_q")) prior))))
     :in-theory (union-theories '(s14-native-cursor-status-state-known svex-env-check-boolmasks
                  (:e svar-p) (:e s14-public-register-key) (:e endp) (:e car) (:e cdr)
                   car-cons cdr-cons)
                 (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-native-endpoint-is-a-binary-word-in-the-cold-environment
   (implies (and (svar-p key) (member-equal key keys))
     (integerp (svex-env-lookup key (s14-native-cold-keys keys powerup))))
   :hints (("Goal" :induct (s14-native-cold-keys keys powerup)
        :in-theory (enable s14-native-cold-keys svex-env-lookup 4vec-fix 4vec-p)))))

(local
 (defthmd s14-integer-powerup-word-has-known-bits
   (implies (integerp word) (4vec-boolmaskp word mask))
   :hints (("Goal" :in-theory (enable 4vec-boolmaskp 4vec->lower 4vec->upper 4vec-p)))))

(defthmd s14-compulsory-reset-establishes-the-entire-small-cursor-status
  (implies (bitp rx)
    (s14-native-cursor-status-state-known (s14-reset-state-actual (s14-native-cold powerup) rx)))
  :hints (("Goal"
     :use ((:instance s14-cursor-status-is-known-after-reset-with-a-known-old-endpoint
              (prior (s14-native-cold powerup)))
           (:instance s14-native-endpoint-is-a-binary-word-in-the-cold-environment
             (key (s14-public-register-key '("core" . "endpoint_select_q")))
             (keys (svex-alist-keys (car (s14-machine-tables)))))
           (:instance s14-integer-powerup-word-has-known-bits
             (word (svex-env-lookup (s14-public-register-key '("core" . "endpoint_select_q"))
                                   (s14-native-cold powerup))) (mask 1)))
     :in-theory (union-theories '(s14-native-cold
                 (:e s14-public-register-key) (:e svar-p) (:e member-equal)
                 (:e s14-machine-tables) (:e car) (:e svex-alist-keys)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))
