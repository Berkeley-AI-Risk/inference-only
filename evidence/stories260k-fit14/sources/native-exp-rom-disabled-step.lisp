(in-package "SV")
(include-book "native-public-rx" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defund s14-exp-disabled-lane-register (lane name)
  (s14-public-register-key
    (list* "core" "exponential"
           (concatenate 'string "value_mem_value_mem_0_" (str::natstr (nfix lane)) "_s")
           name)))

(defun s14-exp-disabled-test (x y)
  (s14-public-limit-term 1 (svex-call '=== (list x y))))

(defun s14-exp-disabled-register-bit (name)
  (s14-public-limit-term 1 (svex-var (s14-public-register-key name))))

(defund s14-exp-latch-disable-guard (lane)
  (svex-call
   'bitand
   (list (s14-exp-disabled-test (s14-public-limit-term 1 (svex-var "core_clk")) 1)
    (svex-call 'bitand
     (list (s14-exp-disabled-test (s14-exp-disabled-register-bit "core_clk") 0)
      (svex-call 'bitand
       (list (s14-exp-disabled-test
                (s14-exp-disabled-register-bit '("core" "exponential" . "GND")) 0)
        (svex-call 'bitand
         (list (s14-exp-disabled-test
                  (s14-exp-disabled-register-bit '("core" "exponential" . "value_mem_21")) 0)
               (s14-exp-disabled-test
                  (s14-public-limit-term 1 (svex-var (s14-exp-disabled-lane-register lane "grstn")))
                  1))))))))))

(defund s14-exp-disabled-old-word (lane)
  (s14-public-limit-term 4 (svex-var (s14-exp-disabled-lane-register lane "bp_reg_sync"))))

(defund s14-exp-disabled-latch-equation (lane)
  (let ((seq (car (s14-machine-tables)))
        (key (s14-exp-disabled-lane-register lane "bp_reg_sync")))
    (with-fast-alist seq
      (s14-public-limit-term 4 (svex-lookup key seq)))))

(defun s14-exp-disabled-hold-equation (lane)
  (svex-call '? (list (s14-exp-latch-disable-guard lane)
                    (s14-exp-disabled-latch-equation lane)
                    (s14-exp-disabled-old-word lane))))

(local
 (defthmd s14-cond-selects-the-real-latch-equation
   (implies (equal (svex-eval guard env) 1)
     (equal (svex-eval (svex-call '? (list guard next old)) env)
            (svex-eval next env)))
   :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply
                                     4vec-? 3vec-?)))))

(local
 (defthmd s14-exp-disabled-latch-can-have-arbitrary-four-valued-bits
   (svex-env-boolmasks-ok env nil)
   :hints (("Goal" :in-theory (enable svex-env-boolmasks-ok svar-boolmasks-lookup
                                     4vec-boolmaskp)))))

(local
 (defun s14-exp-prove-ordinary-disabled-latch (lane name)
  (declare (xargs :mode :program))
  (let* ((lhs (s14-exp-disabled-hold-equation lane))
         (rhs (s14-exp-disabled-old-word lane))
         (proof (s14-public-proof-for-difference
                  (s14-public-bit-difference lhs rhs) nil)))
    `(defthmd ,name
       (implies (equal (svex-eval (s14-exp-latch-disable-guard ,lane) env) 1)
         (equal (svex-eval (s14-exp-disabled-latch-equation ,lane) env)
                (svex-eval (s14-exp-disabled-old-word ,lane) env)))
       :hints (("Goal"
         :use ((:instance s14-public-verified-outputs-agree
                   (lhs (s14-exp-disabled-hold-equation ,lane))
                   (rhs (s14-exp-disabled-old-word ,lane))
                   (masks nil) (proof ',proof))
               (:instance s14-cond-selects-the-real-latch-equation
                   (guard (s14-exp-latch-disable-guard ,lane))
                   (next (s14-exp-disabled-latch-equation ,lane))
                   (old (s14-exp-disabled-old-word ,lane))))
         :in-theory (union-theories '(s14-exp-disabled-hold-equation
                       s14-exp-disabled-latch-can-have-arbitrary-four-valued-bits
                       (:e svar-boolmasks-p) (:e s14-exp-disabled-hold-equation)
                       (:e s14-exp-disabled-old-word) (:e s14-exp-latch-disable-guard)
                       (:e s14-exp-disabled-latch-equation) (:e svex-call)
                       (:e s14-public-bit-difference)
                       (:e s14-snapshot-verified-proof))
                    (theory 'minimal-theory))
         :do-not '(preprocess) :do-not-induct t))))))

(make-event (value (s14-exp-prove-ordinary-disabled-latch 0 's14-exp-disabled-latch-holds-lane-0)))
(make-event (value (s14-exp-prove-ordinary-disabled-latch 1 's14-exp-disabled-latch-holds-lane-1)))
(make-event (value (s14-exp-prove-ordinary-disabled-latch 2 's14-exp-disabled-latch-holds-lane-2)))
(make-event (value (s14-exp-prove-ordinary-disabled-latch 3 's14-exp-disabled-latch-holds-lane-3)))
(make-event (value (s14-exp-prove-ordinary-disabled-latch 4 's14-exp-disabled-latch-holds-lane-4)))
(make-event (value (s14-exp-prove-ordinary-disabled-latch 5 's14-exp-disabled-latch-holds-lane-5)))
(make-event (value (s14-exp-prove-ordinary-disabled-latch 6 's14-exp-disabled-latch-holds-lane-6)))
(make-event (value (s14-exp-prove-ordinary-disabled-latch 7 's14-exp-disabled-latch-holds-lane-7)))

(defthmd s14-all-eight-disabled-fitted-exp-rom-latches-hold-their-actual-prior-word
  (implies (and (natp lane) (< lane 8)
                (equal (svex-eval (s14-exp-latch-disable-guard lane) env) 1))
    (equal (svex-eval (s14-exp-disabled-latch-equation lane) env)
           (svex-eval (s14-exp-disabled-old-word lane) env)))
  :hints (("Goal"
    :use (s14-exp-disabled-latch-holds-lane-0 s14-exp-disabled-latch-holds-lane-1
          s14-exp-disabled-latch-holds-lane-2 s14-exp-disabled-latch-holds-lane-3
          s14-exp-disabled-latch-holds-lane-4 s14-exp-disabled-latch-holds-lane-5
          s14-exp-disabled-latch-holds-lane-6 s14-exp-disabled-latch-holds-lane-7)
    :cases ((equal lane 0) (equal lane 1) (equal lane 2) (equal lane 3)
            (equal lane 4) (equal lane 5) (equal lane 6) (equal lane 7))
    :in-theory (enable natp)
    :do-not-induct t)))
