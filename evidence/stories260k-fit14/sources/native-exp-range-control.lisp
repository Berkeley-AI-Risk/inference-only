(in-package "SV")
(include-book "native-exp-valid-control" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defconst *s14-exp-range-native-row* '("exponential-range" ("core" . "exp_range") 1))

(defund s14-exp-native-prior-word-is-legal ()
 (b* ((endpoint (m5d-vg-status-bit "endpoint_select_q"))
      (low (m5d-vg-pack (m5d-vg-exp-contacts 31)))
      (low-legal (m5d-vg-all (list (m5d-vg-test '< 0 low)
                                  (m5d-vg-test '< low 1073741825)))))
   (svex-call '?
     (list (m5d-vg-test '=== endpoint 1) 1
       (m5d-vg-all (list (m5d-vg-test '=== endpoint 0)
                         (m5d-vg-test '=== low-legal 1)))))))

(defund s14-exp-native-no-range-violation-before-this-edge ()
 (b* ((old-range (m5d-vg-status-bit "exp_range"))
      (old-valid (m5d-vg-status-bit "exp_valid")))
   (m5d-vg-all (list (m5d-vg-test '=== old-range 0)
      (svex-call '? (list (m5d-vg-test '=== old-valid 0) 1
          (m5d-vg-all (list (m5d-vg-test '=== old-valid 1)
                           (s14-exp-native-prior-word-is-legal)))))))))

(make-event
 (b* ((guard (s14-exp-native-no-range-violation-before-this-edge))
      (actual (s14-public-risen-term *s14-exp-range-native-row*))
      (error (s14-slow-direct-error guard actual 0))
      (proof (s14-snapshot-checked-region-certificate error *s14-native-cursor-non-exp-mask*)))
  (value
   `(defthmd s14-actual-exp-sticky-fault-stays-clear-after-a-qualified-legal-response
      (let ((env (s14-public-native-base rst rx prior)))
        (implies (and (bitp rst) (bitp rx) (s14-native-legal-control-statep prior)
                      (s14-native-non-exp-cursor-status-state-known prior)
                      (equal (svex-eval (s14-exp-native-no-range-violation-before-this-edge) env) 1))
          (equal (svex-eval (s14-public-previous-term *s14-exp-range-native-row*)
                            (s14-public-native-high prior rst rx))
                 0)))
      :hints (("Goal"
        :use (s14-non-exp-cursor-mask-follows-from-fitted-prior-state
              (:instance s14-native-verified-live-clock-word-agreement
                 (guard (s14-exp-native-no-range-violation-before-this-edge))
                 (actual (s14-public-risen-term *s14-exp-range-native-row*))
                 (expected 0) (env (s14-public-native-base rst rx prior))
                 (bools *s14-native-cursor-non-exp-mask*) (proof ',proof))
              (:instance s14-fitted-iterative-register-word-is-read-from-the-actual-successor
                          (row *s14-exp-range-native-row*)))
        :in-theory (union-theories '(s14-native-non-exp-cursor-mask-known
                   (:e s14-public-risen-term) (:e s14-exp-native-no-range-violation-before-this-edge)
                   (:e s14-slow-direct-error) (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p)
                   (:e member-equal) (:e cdr) (:e car) car-cons cdr-cons
                   svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
                 (theory 'minimal-theory))
        :do-not '(preprocess) :do-not-induct t))))))
