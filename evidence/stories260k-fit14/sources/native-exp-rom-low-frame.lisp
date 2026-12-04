(in-package "SV")
(include-book "native-exp-rom-disabled-step" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defund s14-exp-fitted-falling-latch (lane)
  (svex-compose (s14-exp-disabled-latch-equation lane) '(("core_clk" . 0))))

(local
 (defthmd s14-exp-falling-latch-admits-arbitrary-prior-bits
   (svex-env-boolmasks-ok env nil)
   :hints (("Goal" :in-theory (enable svex-env-boolmasks-ok svar-boolmasks-lookup
                                     4vec-boolmaskp)))))

(local
 (defun s14-prove-fitted-exp-falling-latch (lane name)
   (declare (xargs :mode :program))
   (b* ((lhs (s14-exp-fitted-falling-latch lane))
        (rhs (s14-exp-disabled-old-word lane))
        (proof (s14-public-proof-for-difference
                 (s14-public-bit-difference lhs rhs) nil)))
     `(defthmd ,name
        (equal (svex-eval (s14-exp-fitted-falling-latch ,lane) env)
               (svex-eval (s14-exp-disabled-old-word ,lane) env))
        :hints (("Goal"
          :use ((:instance s14-public-verified-outputs-agree
                  (lhs (s14-exp-fitted-falling-latch ,lane))
                  (rhs (s14-exp-disabled-old-word ,lane))
                  (masks nil) (proof ',proof)))
          :in-theory (union-theories '(s14-exp-falling-latch-admits-arbitrary-prior-bits
                  (:e svar-boolmasks-p) (:e s14-exp-fitted-falling-latch)
                  (:e s14-exp-disabled-old-word) (:e s14-public-bit-difference)
                  (:e s14-snapshot-verified-proof))
               (theory 'minimal-theory))
          :do-not '(preprocess) :do-not-induct t))))))

(make-event (value (s14-prove-fitted-exp-falling-latch 0 's14-exp-falling-latch-0)))
(make-event (value (s14-prove-fitted-exp-falling-latch 1 's14-exp-falling-latch-1)))
(make-event (value (s14-prove-fitted-exp-falling-latch 2 's14-exp-falling-latch-2)))
(make-event (value (s14-prove-fitted-exp-falling-latch 3 's14-exp-falling-latch-3)))
(make-event (value (s14-prove-fitted-exp-falling-latch 4 's14-exp-falling-latch-4)))
(make-event (value (s14-prove-fitted-exp-falling-latch 5 's14-exp-falling-latch-5)))
(make-event (value (s14-prove-fitted-exp-falling-latch 6 's14-exp-falling-latch-6)))
(make-event (value (s14-prove-fitted-exp-falling-latch 7 's14-exp-falling-latch-7)))

(defthmd s14-driving-clock-low-preserves-the-four-valued-exp-latch-equations
  (implies (and (natp lane) (< lane 8))
    (equal (svex-eval (s14-exp-fitted-falling-latch lane) env)
           (svex-eval (s14-exp-disabled-old-word lane) env)))
  :hints (("Goal"
    :use (s14-exp-falling-latch-0 s14-exp-falling-latch-1
          s14-exp-falling-latch-2 s14-exp-falling-latch-3
          s14-exp-falling-latch-4 s14-exp-falling-latch-5
          s14-exp-falling-latch-6 s14-exp-falling-latch-7)
    :cases ((equal lane 0) (equal lane 1) (equal lane 2) (equal lane 3)
            (equal lane 4) (equal lane 5) (equal lane 6) (equal lane 7))
    :in-theory (enable natp)
    :do-not-induct t)))
