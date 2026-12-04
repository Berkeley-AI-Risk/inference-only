(in-package "SV")
(include-book "native-exp-rom-low-frame" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-exp-rom-disabled-rise" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defun s14-exp-latch-word (lane sequential)
  (4vec-concat 4 (svex-env-lookup
                   (s14-exp-disabled-lane-register lane "bp_reg_sync") sequential) 0))

(local
 (defthmd s14-exp-base-keeps-an-unshadowed-delayed-key
   (implies (and (svar-p key)
                 (not (member-equal key '("service_rst_n" "uart_rx_d")))
                 (not (svex-env-boundp key (cadddr (s14-machine-tables)))))
      (equal (svex-env-lookup key (s14-public-native-base rst rx prior))
             (svex-env-lookup key prior)))
   :hints (("Goal"
     :in-theory (e/d (s14-public-native-base s14-public-base-env
                       svex-env-boundp svex-env-lookup svex-env-lookup-of-append)
                      (s14-machine-tables (:e s14-machine-tables)))))))

(local
 (defthmd s14-exp-latch-key-uses-the-unshadowed-clock-state
   (let ((key (s14-exp-disabled-lane-register lane "bp_reg_sync")))
     (implies (and (natp lane) (< lane 8))
       (and (svex-lookup key (car (s14-machine-tables)))
            (svar-p key)
            (not (member-equal key '("service_rst_n" "uart_rx_d")))
            (not (svex-env-boundp key (cadddr (s14-machine-tables)))))))
   :hints (("Goal"
     :cases ((equal lane 0) (equal lane 1) (equal lane 2) (equal lane 3)
             (equal lane 4) (equal lane 5) (equal lane 6) (equal lane 7))
     :in-theory (union-theories
                   '(natp (:e s14-exp-disabled-lane-register)
                     (:e s14-machine-tables) (:e svex-env-boundp) (:e svex-lookup)
                     (:e svar-p) (:e member-equal) (:e car) (:e cdr))
                   (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-exp-low-latch-composition-by-the-actual-clock-input
   (equal (svex-eval (s14-exp-fitted-falling-latch lane) base)
          (svex-eval (s14-exp-disabled-latch-equation lane)
                     (cons '("core_clk" . 0) base)))
   :hints (("Goal"
     :in-theory (enable s14-exp-fitted-falling-latch svex-eval-of-svex-compose
                         svex-alist-eval)))))

(local
 (defthmd s14-exp-eval-latch-word-form-is-a-projected-environment-lookup
   (equal (svex-eval (s14-public-limit-term 4 (svex-var key)) env)
          (4vec-concat 4 (svex-env-lookup key env) 0))
   :hints (("Goal"
     :in-theory (e/d (s14-public-limit-term svex-eval-of-svex-call svex-eval
                      svex-env-fastlookup svexlist-eval svex-apply)
                     (4vec-concat))))))

(local
 (defthmd s14-exp-eval-raw-latch-equation-is-the-projection-of-its-driver
   (equal (svex-eval (s14-exp-disabled-latch-equation lane) env)
          (4vec-concat 4
             (svex-eval (svex-lookup (s14-exp-disabled-lane-register lane "bp_reg_sync")
                                    (car (s14-machine-tables))) env) 0))
   :hints (("Goal"
     :in-theory (e/d (s14-exp-disabled-latch-equation s14-public-limit-term
                      svex-eval-of-svex-call svexlist-eval svex-apply)
                     (s14-machine-tables (:e s14-machine-tables) 4vec-concat))))))

(defthmd s14-real-low-half-clock-keeps-the-exp-latch-word
  (implies (and (natp lane) (< lane 8))
    (equal (s14-exp-latch-word lane (mv-nth 0 (s14-native-half-clock prior 0 rst rx nil)))
           (s14-exp-latch-word lane prior)))
  :hints (("Goal"
    :use (s14-exp-latch-key-uses-the-unshadowed-clock-state
          (:instance s14-driving-clock-low-preserves-the-four-valued-exp-latch-equations
            (env (s14-public-native-base rst rx prior)))
          (:instance s14-exp-low-latch-composition-by-the-actual-clock-input
            (base (s14-public-native-base rst rx prior)))
          (:instance s14-exp-base-keeps-an-unshadowed-delayed-key
            (key (s14-exp-disabled-lane-register lane "bp_reg_sync"))))
    :in-theory (e/d (s14-exp-latch-word s14-exp-eval-raw-latch-equation-is-the-projection-of-its-driver
               s14-exp-disabled-old-word s14-native-half-clock
               svex-env-lookup-of-svex-alist-eval
               s14-exp-eval-latch-word-form-is-a-projected-environment-lookup
               s14-public-native-base s14-public-base-env svex-env-lookup-of-append)
              (s14-public-limit-term
               s14-machine-tables (:e s14-machine-tables) 4vec-concat))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-exp-disabled-physical-clock-keeps-the-entire-prior-lane-word
  (implies (and (natp lane) (< lane 8)
                (equal (svex-eval (s14-exp-latch-disable-guard lane)
                                  (s14-exp-disabled-rise-lookup prior rst rx)) 1))
    (equal (s14-exp-latch-word lane (s14-public-native-high prior rst rx))
           (s14-exp-latch-word lane prior)))
  :hints (("Goal"
    :use (s14-real-low-half-clock-keeps-the-exp-latch-word
          s14-exp-disabled-real-rising-edge-keeps-the-actual-low-latch-word)
    :in-theory (union-theories '(s14-exp-latch-word) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
