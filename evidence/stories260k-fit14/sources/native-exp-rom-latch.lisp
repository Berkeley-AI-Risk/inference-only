(in-package "SV")
(include-book "native-exp-rom-cut" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-cursor-forms" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-slow-direct" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defun s14-exp-lane-raw-register (lane field)
  (let ((seq (car (s14-machine-tables))))
   (with-fast-alist seq
     (svex-lookup (s14-public-register-key (s14-fitted-exp-lane-path lane field)) seq))))

(defun s14-exp-lane-prior-term (width lane field)
  (s14-public-limit-term width
    (svex-var (s14-public-register-key (s14-fitted-exp-lane-path lane field)))))

(defund s14-exp-native-lane-transfer-enabled (lane)
  (m5d-vg-all
    (list (m5d-vg-test '=== (s14-public-limit-term 1 (svex-var "core_clk")) 1)
          (m5d-vg-test '=== (s14-public-limit-term 1 (svex-var (s14-public-register-key "core_clk"))) 0)
          (m5d-vg-test '=== (s14-public-previous-term '(nil ("core" "exponential" . "GND") 1)) 0)
          (m5d-vg-test '=== (s14-public-previous-term '(nil ("core" "exponential" . "value_mem_21") 1)) 1)
          (m5d-vg-test '=== (s14-exp-lane-prior-term 1 lane "grstn") 1))))

(defund s14-exp-native-lane-q-form (lane)
  (s14-public-limit-term 4 (s14-exp-lane-raw-register lane "bp_reg_sync")))

(local
 (defthmd s14-exp-latch-with-no-boolean-masks-permits-any-data
   (svex-env-boolmasks-ok env nil)
   :hints (("Goal" :in-theory (enable svex-env-boolmasks-ok svar-boolmasks-lookup 4vec-boolmaskp)))))

(defun s14-prove-one-fitted-exp-lane-capture (lane)
  (declare (xargs :mode :program))
  (b* ((guard (s14-exp-native-lane-transfer-enabled lane))
       (next (s14-exp-native-lane-q-form lane))
       (word (s14-exp-lane-prior-term 4 lane "mem_t"))
       (delta (s14-slow-direct-error guard next word))
       (proof (s14-snapshot-checked-region-certificate delta nil))
       (name (acl2::packn-pos (list 's14-fitted-exp-lane-capture- lane)
                             's14-prove-one-fitted-exp-lane-capture)))
   `(defthmd ,name
     (implies (equal (svex-eval (s14-exp-native-lane-transfer-enabled ,lane) env) 1)
       (equal (svex-eval (s14-exp-native-lane-q-form ,lane) env)
              (svex-eval (s14-exp-lane-prior-term 4 ,lane "mem_t") env)))
     :hints (("Goal"
       :use ((:instance s14-native-verified-live-clock-word-agreement
                (bools nil) (proof ',proof)
                (guard (s14-exp-native-lane-transfer-enabled ,lane))
                (actual (s14-exp-native-lane-q-form ,lane))
                (expected (s14-exp-lane-prior-term 4 ,lane "mem_t"))))
       :in-theory (union-theories '((:e svar-boolmasks-p) s14-exp-latch-with-no-boolean-masks-permits-any-data
                   (:e s14-snapshot-verified-proof) (:e s14-slow-direct-error)
                   (:e s14-exp-native-lane-transfer-enabled) (:e s14-exp-native-lane-q-form)
                   (:e s14-exp-lane-prior-term))
                (theory 'minimal-theory))
       :do-not '(preprocess) :do-not-induct t)))))

(make-event (value (s14-prove-one-fitted-exp-lane-capture 0)))
(make-event (value (s14-prove-one-fitted-exp-lane-capture 1)))
(make-event (value (s14-prove-one-fitted-exp-lane-capture 2)))
(make-event (value (s14-prove-one-fitted-exp-lane-capture 3)))
(make-event (value (s14-prove-one-fitted-exp-lane-capture 4)))
(make-event (value (s14-prove-one-fitted-exp-lane-capture 5)))
(make-event (value (s14-prove-one-fitted-exp-lane-capture 6)))
(make-event (value (s14-prove-one-fitted-exp-lane-capture 7)))

(local
 (defthmd s14-exp-legal-lane-is-one-of-the-eight-fitted-macros
  (implies (and (natp lane) (< lane 8))
    (or (equal lane 0) (equal lane 1) (equal lane 2) (equal lane 3)
        (equal lane 4) (equal lane 5) (equal lane 6) (equal lane 7)))
  :hints (("Goal" :in-theory (enable natp) :do-not-induct t))))

(defthmd s14-all-native-exp-lookup-registers-capture-the-real-old-port-word
  (implies (and (natp lane) (< lane 8)
                (equal (svex-eval (s14-exp-native-lane-transfer-enabled lane) env) 1))
    (equal (svex-eval (s14-exp-native-lane-q-form lane) env)
           (svex-eval (s14-exp-lane-prior-term 4 lane "mem_t") env)))
  :hints (("Goal"
    :use (s14-exp-legal-lane-is-one-of-the-eight-fitted-macros
          s14-fitted-exp-lane-capture-0 s14-fitted-exp-lane-capture-1
          s14-fitted-exp-lane-capture-2 s14-fitted-exp-lane-capture-3
          s14-fitted-exp-lane-capture-4 s14-fitted-exp-lane-capture-5
          s14-fitted-exp-lane-capture-6 s14-fitted-exp-lane-capture-7)
    :cases ((equal lane 0) (equal lane 1) (equal lane 2) (equal lane 3)
            (equal lane 4) (equal lane 5) (equal lane 6) (equal lane 7))
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)))
