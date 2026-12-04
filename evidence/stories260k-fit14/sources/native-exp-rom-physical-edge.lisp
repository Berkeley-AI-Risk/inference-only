(in-package "SV")
(include-book "native-exp-rom-board-port" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-exp-rom-latch" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(defund s14-exp-native-rise-expression-env (prior rst rx)
  (b* (((mv low &) (s14-native-half-clock prior 0 rst rx nil)))
    (cons '("core_clk" . 1) (s14-public-native-base rst rx low))))

(defund s14-exp-native-lane-registered-word (lane high)
  (4vec-concat 4
    (svex-env-lookup (s14-public-register-key (s14-fitted-exp-lane-path lane "bp_reg_sync")) high) 0))

(local
 (defthmd s14-exp-eval-of-four-bit-projection
   (equal (svex-eval (s14-public-limit-term 4 term) env)
          (4vec-concat 4 (svex-eval term env) 0))
   :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval-of-svex-call
                          svexlist-eval svex-apply)))))

(local
 (defthmd s14-exp-native-lane-q-form-is-read-from-the-actual-successor-env
  (implies (s14-exp-lane-raw-register lane "bp_reg_sync")
   (equal (s14-exp-native-lane-registered-word lane (s14-public-native-high prior rst rx))
          (svex-eval (s14-exp-native-lane-q-form lane)
                     (s14-exp-native-rise-expression-env prior rst rx))))
  :hints (("Goal"
    :in-theory (union-theories '(s14-exp-native-lane-registered-word s14-exp-native-lane-q-form
        s14-exp-lane-raw-register s14-exp-native-rise-expression-env s14-public-native-high
        s14-native-observed-rise s14-native-half-clock s14-public-native-base
        s14-public-base-env s14-exp-eval-of-four-bit-projection
        svex-env-lookup-of-svex-alist-eval acl2::mv-nth (:e acl2::mv-nth) car-cons cdr-cons (:e zp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-exp-physical-lane-register-and-port-bindings
   (implies (and (natp lane) (< lane 8))
        (and (s14-exp-lane-raw-register lane "bp_reg_sync")
             (not (svex-env-boundp
                   (s14-public-register-key (s14-fitted-exp-lane-path lane "mem_t"))
                   (cadddr (s14-machine-tables))))))
   :hints (("Goal"
     :cases ((equal lane 0) (equal lane 1) (equal lane 2) (equal lane 3)
             (equal lane 4) (equal lane 5) (equal lane 6) (equal lane 7))
     :in-theory (union-theories '(natp (:e s14-exp-lane-raw-register) (:e svex-env-boundp)
               (:e s14-public-register-key) (:e s14-fitted-exp-lane-path)
               (:e s14-machine-tables) (:e car) (:e cdr))
           (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-exp-port-register-misses-the-three-sampled-pins
   (implies (and (natp lane) (< lane 8))
     (let ((key (s14-public-register-key (s14-fitted-exp-lane-path lane "mem_t"))))
       (and (svar-p key)
            (not (equal key "core_clk"))
            (not (equal key "service_rst_n"))
            (not (equal key "uart_rx_d")))))
   :hints (("Goal" :cases ((equal lane 0) (equal lane 1) (equal lane 2) (equal lane 3)
             (equal lane 4) (equal lane 5) (equal lane 6) (equal lane 7))
     :in-theory (union-theories '(natp (:e s14-public-register-key) (:e svar-p)
                         (:e s14-fitted-exp-lane-path)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-exp-port-lookup-of-a-pin-binding
   (equal (svex-env-lookup key (cons (cons pin value) rest))
          (if (equal (svar-fix key) pin) (4vec-fix value)
              (svex-env-lookup key rest)))
   :hints (("Goal" :in-theory (enable svex-env-lookup)))))

(local
 (defthmd s14-exp-eval-of-variable-is-the-actual-env-lookup
   (implies (svar-p key)
      (equal (svex-eval (svex-var key) env) (svex-env-lookup key env)))
   :hints (("Goal" :in-theory (enable svex-eval svex-env-fastlookup)))))

(local
 (defthmd s14-exp-native-port-sample-in-the-rise-is-the-actual-low-word
  (implies (and (natp lane) (< lane 8))
   (equal (svex-eval (s14-exp-lane-prior-term 4 lane "mem_t")
                    (s14-exp-native-rise-expression-env prior rst rx))
          (4vec-concat 4 (s14-exp-native-prior-physical-port-value lane prior rst rx) 0)))
  :hints (("Goal"
    :use (s14-exp-physical-lane-register-and-port-bindings
          s14-exp-port-register-misses-the-three-sampled-pins)
    :in-theory (union-theories '(s14-exp-lane-prior-term
                s14-exp-native-rise-expression-env s14-exp-native-prior-physical-port-value
                s14-public-native-base s14-public-base-env s14-exp-eval-of-four-bit-projection
                s14-exp-eval-of-variable-is-the-actual-env-lookup svex-env-lookup-of-append
                s14-exp-port-lookup-of-a-pin-binding svar-fix-when-svar-p
                acl2::mv-nth (:e acl2::mv-nth) car-cons cdr-cons (:e zp))
              (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-exp-physical-capture-uses-the-actual-sampled-address
 (implies (and (natp lane) (< lane 8)
               (s14-fitted-exp-memory-input-term lane)
               (equal (svex-eval (s14-exp-native-lane-transfer-enabled lane)
                                 (s14-exp-native-rise-expression-env prior rst rx)) 1))
   (equal (s14-exp-native-lane-registered-word lane (s14-public-native-high prior rst rx))
          (4vec-concat 4 (s14-exp-native-cut-lane-eval lane prior rst rx) 0)))
 :hints (("Goal"
   :use (s14-exp-physical-lane-register-and-port-bindings
         s14-exp-native-lane-q-form-is-read-from-the-actual-successor-env
         (:instance s14-all-native-exp-lookup-registers-capture-the-real-old-port-word
             (env (s14-exp-native-rise-expression-env prior rst rx)))
         s14-exp-native-port-sample-in-the-rise-is-the-actual-low-word
         s14-exp-every-actual-low-port-equals-its-compact-address-lookup)
   :in-theory (theory 'minimal-theory)
   :do-not '(preprocess) :do-not-induct t)))
