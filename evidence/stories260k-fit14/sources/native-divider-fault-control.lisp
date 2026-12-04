(in-package "SV")
(include-book "native-slow-clock-public-controls" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defconst *s14-divider-fault-row* '("divider-fault" ("core" . "div_fault") 1))
(defconst *s14-divider-zero-row* '("divider-zero" ("core" "divider" . "divide_by_zero_q") 1))

(defund s14-native-divider-fault-next ()
 (b* ((cursor (m5d-vg-prior-terms *m5d-vg-cursor-fields*))
      (age (nth 3 cursor))
      (op (car (m5d-vg-decoder)))
      (rst (s14-public-limit-term 1 (svex-var "service_rst_n")))
      (permit (m5d-vg-contact "chip/service/n216_7"))
      (live (m5d-vg-all (list (m5d-vg-test '=== (car cursor) 1)
                              (m5d-vg-test '=== (cadr cursor) 0)
                              (m5d-vg-test '=== op 9))))
      (busy (s14-public-previous-term (car (s14-slow-projected-control-rows nil :busy))))
      (valid (s14-public-previous-term (car (s14-slow-projected-control-rows nil :valid))))
      (count (s14-public-previous-term (car (s14-slow-projected-control-rows nil :iteration))))
      (fault (s14-public-previous-term *s14-divider-fault-row*))
      (zero (s14-public-previous-term *s14-divider-zero-row*))
      (last (m5d-vg-all (list busy (m5d-vg-test '=== count 63))))
      (load (m5d-vg-all (list live (m5d-vg-test '=== age 2)
                            (m5d-vg-test '=== busy 0) (m5d-vg-test '=== valid 0))))
      (consume (m5d-vg-all (list live valid (m5d-vg-test '=== age 127)))))
  (s14-slow-projected-control-select (m5d-vg-all (list rst permit))
    (s14-slow-projected-control-select last zero
      (s14-slow-projected-control-select consume 0
        (s14-slow-projected-control-select load 0 fault)))
    0)))

(make-event
 (b* ((guard (s14-slow-projected-control-guard nil))
      (actual (s14-public-risen-term *s14-divider-fault-row*))
      (want (s14-native-divider-fault-next))
      (error (s14-slow-direct-error guard actual want))
      (masks *s14-cursor-slow-control-input-masks*)
      (proof (s14-snapshot-checked-region-certificate error masks)))
  (value
   `(defthmd s14-fitted-divider-fault-marks-exactly-the-accepted-zero-denominator
      (implies (and (s14-cursor-slow-control-inputs-known env)
                    (equal (svex-eval (s14-slow-projected-control-guard nil) env) 1))
        (equal (svex-eval (s14-public-risen-term *s14-divider-fault-row*) env)
               (svex-eval (s14-native-divider-fault-next) env)))
      :hints (("Goal"
        :use ((:instance s14-native-verified-live-clock-word-agreement
                 (guard (s14-slow-projected-control-guard nil))
                 (actual (s14-public-risen-term *s14-divider-fault-row*))
                 (expected (s14-native-divider-fault-next))
                 (bools *s14-cursor-slow-control-input-masks*) (proof ',proof)))
        :in-theory (union-theories '(s14-cursor-slow-control-inputs-known
                   (:e s14-slow-projected-control-guard) (:e s14-public-risen-term)
                   (:e s14-native-divider-fault-next) (:e s14-slow-direct-error)
                   (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p))
                 (theory 'minimal-theory))
        :do-not '(preprocess) :do-not-induct t))))))
