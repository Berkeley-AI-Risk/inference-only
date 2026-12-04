(in-package "SV")
(include-book "native-cursor-scoped-sample" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-slow-direct" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-iterative-view" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defconst *s14-exp-valid-native-row* '("exponential-valid" ("core" . "exp_valid") 1))

(defund s14-exp-native-next-request ()
 (b* ((cursor (m5d-vg-prior-terms *m5d-vg-cursor-fields*))
      (age (nth 3 cursor))
      (op (car (m5d-vg-decoder)))
      (rst (s14-public-limit-term 1 (svex-var "service_rst_n")))
      (permit (m5d-vg-contact "chip/service/n216_7")))
   (m5d-vg-all (list (m5d-vg-test '=== rst 1) (m5d-vg-test '=== permit 1)
                    (m5d-vg-test '=== (car cursor) 1) (m5d-vg-test '=== (cadr cursor) 0)
                    (m5d-vg-test '=== age 1) (m5d-vg-test '=== op 2)))))

(make-event
 (b* ((actual (s14-public-risen-term *s14-exp-valid-native-row*))
      (expected (s14-exp-native-next-request))
      (error (s14-slow-direct-error 1 actual expected))
      (proof (s14-snapshot-checked-region-certificate error *s14-native-cursor-non-exp-mask*)))
   (value
    `(defthmd s14-real-exp-response-valid-is-the-preceding-qualified-request
       (implies (and (bitp rst) (bitp rx) (s14-native-legal-control-statep prior)
                     (s14-native-non-exp-cursor-status-state-known prior))
         (equal (svex-eval (s14-public-previous-term *s14-exp-valid-native-row*)
                           (s14-public-native-high prior rst rx))
                (svex-eval (s14-exp-native-next-request) (s14-public-native-base rst rx prior))))
       :hints (("Goal"
          :use (s14-non-exp-cursor-mask-follows-from-fitted-prior-state
                (:instance s14-native-verified-live-clock-word-agreement
                   (guard 1) (actual (s14-public-risen-term *s14-exp-valid-native-row*))
                   (expected (s14-exp-native-next-request))
                   (env (s14-public-native-base rst rx prior))
                   (bools *s14-native-cursor-non-exp-mask*) (proof ',proof))
                (:instance s14-fitted-iterative-register-word-is-read-from-the-actual-successor
                   (row *s14-exp-valid-native-row*)))
          :in-theory (union-theories '(s14-native-non-exp-cursor-mask-known
                     (:e s14-public-risen-term) (:e s14-exp-native-next-request)
                     (:e s14-slow-direct-error) (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p)
                     (:e member-equal) (:e cdr) (:e car) car-cons cdr-cons
                     svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
                    (theory 'minimal-theory))
          :do-not '(preprocess) :do-not-induct t))))))
