(in-package "SV")
(include-book "native-exp-rom-selected-word" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-exp-valid-control" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-exp-request-route" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defconst *s14-exp-operand-prior-masks*
 (s14-cursor-merge-mask-lists
  (s14-public-width-masks '(("a_operand" ("core" . "a_operand") 64)))
  *s14-native-cursor-non-exp-mask*))
(defun s14-exp-operand-sample-proof (lane name)
  (declare (xargs :mode :program))
  (b* ((g (s14-exp-native-next-request))
       (out (s14-exp-fitted-binary-response-route lane))
       (delta (s14-slow-direct-error g out 1))
       (pf (s14-snapshot-checked-region-certificate delta *s14-exp-operand-prior-masks*)))
    `(defthmd ,name
      (implies (and (svex-env-boolmasks-ok env *s14-exp-operand-prior-masks*)
                    (equal (svex-eval (s14-exp-native-next-request) env) 1))
        (equal (svex-eval (s14-exp-fitted-binary-response-route ,lane) env) 1))
      :hints (("Goal"
        :use ((:instance s14-native-verified-live-clock-word-agreement
               (guard (s14-exp-native-next-request)) (actual (s14-exp-fitted-binary-response-route ,lane))
               (expected 1) (proof ',pf) (bools *s14-exp-operand-prior-masks*)))
        :in-theory (union-theories '((:e s14-exp-native-next-request)
                     (:e s14-exp-fitted-binary-response-route) (:e s14-slow-direct-error)
                     (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p)
                     (:e svex-kind) (:e svex-quote->val) svex-eval-of-quoted)
                    (theory 'minimal-theory))
        :do-not '(preprocess) :do-not-induct t)))))

(make-event (value (s14-exp-operand-sample-proof 0 's14-exp-operand-lane-0)))
(make-event (value (s14-exp-operand-sample-proof 1 's14-exp-operand-lane-1)))
(make-event (value (s14-exp-operand-sample-proof 2 's14-exp-operand-lane-2)))
(make-event (value (s14-exp-operand-sample-proof 3 's14-exp-operand-lane-3)))
(make-event (value (s14-exp-operand-sample-proof 4 's14-exp-operand-lane-4)))
(make-event (value (s14-exp-operand-sample-proof 5 's14-exp-operand-lane-5)))
(make-event (value (s14-exp-operand-sample-proof 6 's14-exp-operand-lane-6)))
(make-event (value (s14-exp-operand-sample-proof 7 's14-exp-operand-lane-7)))

(defthmd s14-exp-operand-mask-qualifies-all-eight-native-lookup-lanes
 (implies (and (natp lane) (< lane 8)
               (svex-env-boolmasks-ok env *s14-exp-operand-prior-masks*)
               (equal (svex-eval (s14-exp-native-next-request) env) 1))
   (equal (svex-eval (s14-exp-fitted-binary-response-route lane) env) 1))
 :hints (("Goal" :cases ((equal lane 0) (equal lane 1) (equal lane 2) (equal lane 3) (equal lane 4) (equal lane 5) (equal lane 6) (equal lane 7))
     :use (s14-exp-operand-lane-0
            s14-exp-operand-lane-1
            s14-exp-operand-lane-2
            s14-exp-operand-lane-3
            s14-exp-operand-lane-4
            s14-exp-operand-lane-5
            s14-exp-operand-lane-6
            s14-exp-operand-lane-7)
     :in-theory (union-theories '(natp) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))
