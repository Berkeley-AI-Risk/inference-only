(in-package "SV")
(include-book "native-exp-rom-disabled-step" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-exp-rom-idle-constants" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-exp-rom-clock-bit" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund s14-exp-disabled-rise-lookup (prior rst rx)
  (mv-let (low contacts) (s14-native-half-clock prior 0 rst rx nil)
    (declare (ignore contacts))
    (cons '("core_clk" . 1) (s14-public-native-base rst rx low))))

(local
 (defthmd s14-exp-rising-pins-keep-every-unshadowed-delay-key
   (let ((base (cons '("core_clk" . 1) (s14-public-native-base rst rx low))))
     (implies (and (svar-p key) (not (member-equal key '("core_clk" "service_rst_n" "uart_rx_d")))
                   (not (svex-env-boundp key (cadddr (s14-machine-tables)))))
         (equal (svex-env-lookup key base) (svex-env-lookup key low))))
   :hints (("Goal" :in-theory (e/d (s14-public-native-base s14-public-base-env
                                    svex-env-boundp svex-env-lookup svex-env-lookup-of-append)
                                   (s14-machine-tables (:e s14-machine-tables)))))))

(local
 (defthmd s14-each-exp-latch-has-an-unshadowed-delayed-equation
  (let ((key (s14-exp-disabled-lane-register lane "bp_reg_sync")))
    (implies (and (natp lane) (< lane 8))
      (and (svar-p key)
           (not (member-equal key '("core_clk" "service_rst_n" "uart_rx_d")))
           (not (svex-env-boundp key (cadddr (s14-machine-tables))))
           (svex-lookup key (car (s14-machine-tables))))))
  :hints (("Goal"
    :cases ((equal lane 0) (equal lane 1) (equal lane 2) (equal lane 3)
            (equal lane 4) (equal lane 5) (equal lane 6) (equal lane 7))
    :in-theory (union-theories '(natp (:e s14-exp-disabled-lane-register)
                 (:e s14-machine-tables) (:e svex-env-boundp) (:e svex-lookup)
                 (:e svar-p) (:e member-equal) (:e car) (:e cdr))
                               (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-evaluating-the-raw-exp-latch-variable-is-its-environment-lookup
   (equal (svex-eval (svex-var key) env) (svex-env-lookup key env))
   :hints (("Goal" :in-theory (enable svex-eval svex-env-fastlookup)))))

(defthmd s14-exp-disabled-real-rising-edge-keeps-the-actual-low-latch-word
  (let* ((low (mv-nth 0 (s14-native-half-clock prior 0 rst rx nil)))
         (next (s14-public-native-high prior rst rx))
         (key (s14-exp-disabled-lane-register lane "bp_reg_sync"))
         (base (s14-exp-disabled-rise-lookup prior rst rx)))
    (implies (and (natp lane) (< lane 8)
                  (equal (svex-eval (s14-exp-latch-disable-guard lane) base) 1))
       (equal (4vec-concat 4 (svex-env-lookup key next) 0)
              (4vec-concat 4 (svex-env-lookup key low) 0))))
 :hints (("Goal"
   :use (s14-each-exp-latch-has-an-unshadowed-delayed-equation
         (:instance s14-all-eight-disabled-fitted-exp-rom-latches-hold-their-actual-prior-word
              (env (s14-exp-disabled-rise-lookup prior rst rx)))
         (:instance s14-exp-rising-pins-keep-every-unshadowed-delay-key
              (low (mv-nth 0 (s14-native-half-clock prior 0 rst rx nil)))
              (key (s14-exp-disabled-lane-register lane "bp_reg_sync"))))
   :in-theory (e/d (s14-exp-disabled-latch-equation s14-exp-disabled-old-word
                   s14-exp-disabled-rise-lookup s14-public-native-high s14-native-observed-rise
                   s14-native-half-clock s14-public-native-base s14-public-base-env
                   svex-env-lookup-of-svex-alist-eval svex-eval-of-svex-call
                   s14-evaluating-the-raw-exp-latch-variable-is-its-environment-lookup
                   svexlist-eval svex-apply s14-public-limit-term)
                  (s14-machine-tables (:e s14-machine-tables) 4vec-concat))
   :do-not '(preprocess) :do-not-induct t)))
