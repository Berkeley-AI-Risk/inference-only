(in-package "SV")
(include-book "routed-kv-selector-invariant" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (acl2::set-slow-alist-action nil))

(local
 (defund s14-kv-reset-selector-form (v)
   (svex-rewrite-top
    (svex-compose (s14-public-register-form (s14-kv-depth-selector v))
                  '(("service_rst_n" . 0))))))

(local
 (defthmd s14-kv-reset-form-is-the-old-bit
   (implies (booleanp v)
     (equal (s14-kv-reset-selector-form v)
            (s14-public-previous-term (list nil (s14-kv-depth-selector v) 1))))
   :hints (("Goal" :cases ((equal v t))
     :in-theory (union-theories '(booleanp s14-kv-depth-selector (:e s14-kv-reset-selector-form)
                   (:e s14-public-previous-term) (:e equal) (:e cons))
                  (theory 'minimal-theory))))))

(local
 (defthm s14-kv-duplicate-zero-keeps-every-lookup
   (equal (svex-env-lookup key (list* '("service_rst_n" . 0) '("service_rst_n" . 0) tail))
          (svex-env-lookup key (cons '("service_rst_n" . 0) tail)))
   :hints (("Goal" :in-theory (enable svex-env-lookup)))))

(local
 (defthmd s14-kv-duplicate-zero-keeps-the-sampled-environment
   (svex-envs-agree keys (list* '("service_rst_n" . 0) '("service_rst_n" . 0) tail)
                    (cons '("service_rst_n" . 0) tail))
   :hints (("Goal" :induct (len keys) :in-theory (enable len svex-envs-agree)))))

(local
 (defthmd s14-kv-zero-reset-substitution-preserves-evaluation
   (let ((env (s14-public-native-base 0 rx prior)))
     (equal (svex-eval (svex-rewrite-top (svex-compose term '(("service_rst_n" . 0)))) env)
            (svex-eval term env)))
   :hints (("Goal"
     :use ((:instance s14-kv-duplicate-zero-keeps-the-sampled-environment
              (keys (svex-vars term))
              (tail (cons (cons "uart_rx_d" rx) (append (cadddr (s14-machine-tables)) prior)))))
     :in-theory (union-theories '(svex-eval-when-envs-agree svex-rewrite-top-correct
          svex-eval-of-svex-compose s14-public-native-base s14-public-base-env
          svex-alist-eval svex-eval-of-quoted binary-append (:e svar-p)
          (:e svex-kind) (:e svex-quote->val) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-kv-selector-lookup-skips-the-sampled-pin-pair
   (implies (and (not (equal (svar-fix key) "service_rst_n"))
                 (not (equal (svar-fix key) "uart_rx_d")))
     (equal (svex-env-lookup key (list* (cons "service_rst_n" rst) (cons "uart_rx_d" rx) tail))
            (svex-env-lookup key tail)))
   :hints (("Goal" :in-theory (enable svex-env-lookup) :do-not-induct t))))

(local
 (defthmd s14-kv-reset-base-keeps-the-old-selector
   (implies (booleanp v)
     (equal (svex-env-lookup (s14-public-register-key (s14-kv-depth-selector v))
                            (s14-public-native-base 0 rx prior))
            (svex-env-lookup (s14-public-register-key (s14-kv-depth-selector v)) prior)))
   :hints (("Goal" :cases ((equal v t))
     :use ((:instance m5d-kv-raw-previous-state-is-the-actual-delayed-register
                    (name (s14-kv-depth-selector v))))
     :in-theory (union-theories
       '(s14-public-native-base s14-public-base-env s14-kv-selector-lookup-skips-the-sampled-pin-pair
         booleanp s14-kv-depth-selector (:e s14-public-register-key) (:e svar-fix) (:e equal)
         (:e cons))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-kv-eval-of-old-selector-slice
   (equal (svex-eval (s14-public-previous-term (list nil name 1)) env)
          (4vec-concat 1 (svex-env-lookup (s14-public-register-key name) env) 0))
   :hints (("Goal"
     :in-theory (e/d (s14-public-previous-term s14-public-limit-term svex-eval svexlist-eval svex-apply)
                    (svex-env-lookup 4vec-concat))))))

(defthmd s14-qualified-reset-retains-the-physical-kv-selector-bit
  (implies (and (booleanp v) (bitp rx))
    (equal (svex-env-lookup (s14-public-register-key (s14-kv-depth-selector v))
                           (s14-public-native-high prior 0 rx))
           (4vec-concat 1
              (svex-env-lookup (s14-public-register-key (s14-kv-depth-selector v)) prior) 0)))
  :hints (("Goal"
    :use ((:instance s14-public-fitted-register-on-the-real-rising-edge
                     (name (s14-kv-depth-selector v)) (rst 0))
          (:instance s14-kv-zero-reset-substitution-preserves-evaluation
                     (term (s14-public-register-form (s14-kv-depth-selector v))))
          s14-kv-reset-form-is-the-old-bit
          s14-kv-reset-base-keeps-the-old-selector
          (:instance s14-kv-eval-of-old-selector-slice
                     (name (s14-kv-depth-selector v)) (env (s14-public-native-base 0 rx prior))))
    :in-theory (union-theories '(s14-kv-reset-selector-form (:e bitp))
               (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-kv-one-bit-truncation-preserves-known-mask
   (implies (4vec-boolmaskp word 1)
     (4vec-boolmaskp (4vec-concat 1 word 0) 1))
   :hints (("Goal"
     :in-theory (enable 4vec-boolmaskp 4vec-concat 4vec 4vec->lower 4vec->upper 2vec-p 2vec->val))
     (bitops::logbitp-reasoning))))

(defthmd s14-kv-depth-bits-remain-known-on-a-reset-edge
  (implies (and (bitp rx) (s14-kv-depth-bits-known prior))
    (s14-kv-depth-bits-known (s14-public-native-high prior 0 rx)))
  :hints (("Goal"
    :in-theory (union-theories '(s14-kv-depth-bits-known s14-kv-depth-bit-known
          s14-qualified-reset-retains-the-physical-kv-selector-bit
          s14-kv-one-bit-truncation-preserves-known-mask (:e booleanp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-kv-cold-native-lookup-is-an-integer
   (implies (and (svar-p key) (member-equal key keys))
     (integerp (svex-env-lookup key (s14-native-cold-keys keys powerup))))
   :hints (("Goal" :induct (s14-native-cold-keys keys powerup)
     :in-theory (enable s14-native-cold-keys svex-env-lookup 4vec-fix 4vec-p)))))

(local
 (defthmd s14-kv-cold-integer-has-a-known-bit
   (implies (integerp word) (4vec-boolmaskp word 1))
   :hints (("Goal" :in-theory (enable 4vec-boolmaskp 4vec->lower 4vec->upper 4vec-p)))))

(local
 (defthmd s14-kv-physical-selectors-are-binary-cold-keys
   (s14-kv-depth-bit-known v (s14-native-cold powerup))
   :hints (("Goal" :cases (v)
     :use ((:instance s14-kv-cold-native-lookup-is-an-integer
              (key (s14-public-register-key (s14-kv-depth-selector v)))
              (keys (svex-alist-keys (car (s14-machine-tables))))))
     :in-theory (union-theories '(s14-kv-depth-bit-known s14-native-cold
           s14-kv-cold-integer-has-a-known-bit s14-kv-depth-selector
           (:e s14-public-register-key) (:e svar-p) (:e member-equal)
           (:e s14-machine-tables) (:e car) (:e svex-alist-keys))
         (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-kv-depth-bits-are-known-after-compulsory-reset
  (implies (bitp rx)
    (s14-kv-depth-bits-known (s14-public-native-high (s14-native-cold powerup) 0 rx)))
  :hints (("Goal"
    :use ((:instance s14-kv-depth-bits-remain-known-on-a-reset-edge (prior (s14-native-cold powerup))))
    :in-theory (union-theories '(s14-kv-physical-selectors-are-binary-cold-keys s14-kv-depth-bits-known)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
