(in-package "SV")
(include-book "native-exp-rom-selected-word" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-exp-valid-control" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defund s14-exp-fitted-input-capture-term (lane)
  (s14-public-rising-form (s14-exp-native-lane-transfer-enabled lane)
                          (car (s14-machine-tables)) (cadddr (s14-machine-tables))))

(defund s14-exp-fitted-address-on-the-physical-setup-half-clock ()
  (svex-compose (s14-exp-native-board-address-form) '(("core_clk" . 0))))

(defconst *s14-exp-fitted-index-type-masks*
 (s14-cursor-merge-mask-lists
  (s14-public-width-masks '(("a pre-issue fetch" ("core" . "a_fetch") 64)
                            ("a operand" ("core" . "a_operand") 64)
                            ("a memory word" ("core" . "a_q") 64)))
  *s14-native-cursor-non-exp-mask*))

(defund s14-exp-fitted-binary-response-route (lane)
  (let* ((endpoint (s14-public-risen-term '("exponential-endpoint" ("core" . "endpoint_select_q") 1)))
         (address (s14-exp-fitted-address-on-the-physical-setup-half-clock)))
    (m5d-vg-all
       (list (m5d-vg-test '=== (s14-public-unsigned-check 1 endpoint) -1)
             (m5d-vg-imp (m5d-vg-test '=== endpoint 0)
               (m5d-vg-all
                 (list (s14-exp-fitted-input-capture-term lane)
                       (m5d-vg-test '=== (s14-public-unsigned-check 12 address) -1))))))))

(defun s14-exp-fitted-sample-proof (lane name)
  (declare (xargs :mode :program))
  (b* ((g (s14-exp-native-next-request))
       (out (s14-exp-fitted-binary-response-route lane))
       (delta (s14-slow-direct-error g out 1))
       (pf (s14-snapshot-checked-region-certificate delta *s14-exp-fitted-index-type-masks*)))
    `(defthmd ,name
      (implies (and (svex-env-boolmasks-ok env *s14-exp-fitted-index-type-masks*)
                    (equal (svex-eval (s14-exp-native-next-request) env) 1))
        (equal (svex-eval (s14-exp-fitted-binary-response-route ,lane) env) 1))
      :hints (("Goal"
        :use ((:instance s14-native-verified-live-clock-word-agreement
               (guard (s14-exp-native-next-request)) (actual (s14-exp-fitted-binary-response-route ,lane))
               (expected 1) (proof ',pf) (bools *s14-exp-fitted-index-type-masks*)))
        :in-theory (union-theories '((:e s14-exp-native-next-request)
                     (:e s14-exp-fitted-binary-response-route) (:e s14-slow-direct-error)
                     (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p)
                     (:e svex-kind) (:e svex-quote->val) svex-eval-of-quoted)
                    (theory 'minimal-theory))
        :do-not '(preprocess) :do-not-induct t)))))

(make-event (value (s14-exp-fitted-sample-proof 0 's14-fitted-exp-address-and-enable-at-lane-0)))
(make-event (value (s14-exp-fitted-sample-proof 1 's14-fitted-exp-address-and-enable-at-lane-1)))
(make-event (value (s14-exp-fitted-sample-proof 2 's14-fitted-exp-address-and-enable-at-lane-2)))
(make-event (value (s14-exp-fitted-sample-proof 3 's14-fitted-exp-address-and-enable-at-lane-3)))
(make-event (value (s14-exp-fitted-sample-proof 4 's14-fitted-exp-address-and-enable-at-lane-4)))
(make-event (value (s14-exp-fitted-sample-proof 5 's14-fitted-exp-address-and-enable-at-lane-5)))
(make-event (value (s14-exp-fitted-sample-proof 6 's14-fitted-exp-address-and-enable-at-lane-6)))
(make-event (value (s14-exp-fitted-sample-proof 7 's14-fitted-exp-address-and-enable-at-lane-7)))

(defthmd s14-qualified-exponential-request-establishes-defined-endpoint-and-every-required-capture
 (implies (and (natp lane) (< lane 8)
               (svex-env-boolmasks-ok env *s14-exp-fitted-index-type-masks*)
               (equal (svex-eval (s14-exp-native-next-request) env) 1))
   (equal (svex-eval (s14-exp-fitted-binary-response-route lane) env) 1))
 :hints (("Goal" :cases ((equal lane 0) (equal lane 1) (equal lane 2) (equal lane 3) (equal lane 4) (equal lane 5) (equal lane 6) (equal lane 7))
     :use (s14-fitted-exp-address-and-enable-at-lane-0
            s14-fitted-exp-address-and-enable-at-lane-1
            s14-fitted-exp-address-and-enable-at-lane-2
            s14-fitted-exp-address-and-enable-at-lane-3
            s14-fitted-exp-address-and-enable-at-lane-4
            s14-fitted-exp-address-and-enable-at-lane-5
            s14-fitted-exp-address-and-enable-at-lane-6
            s14-fitted-exp-address-and-enable-at-lane-7)
     :in-theory (union-theories '(natp) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))
