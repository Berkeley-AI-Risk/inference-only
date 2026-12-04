(in-package "SV")
(include-book "native-divider-fault-control" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defund s14-divider-live-request-edge ()
  (let ((cursor (m5d-vg-prior-terms *m5d-vg-cursor-fields*))
        (busy (s14-public-previous-term (car (s14-slow-projected-control-rows nil :busy))))
        (valid (s14-public-previous-term (car (s14-slow-projected-control-rows nil :valid)))))
    (m5d-vg-all (list (s14-public-limit-term 1 (svex-var "service_rst_n"))
                     (m5d-vg-contact "chip/service/n216_7")
                     (m5d-vg-test '=== (car cursor) 1)
                     (m5d-vg-test '=== (cadr cursor) 0)
                     (m5d-vg-test '=== (car (m5d-vg-decoder)) 9)
                     (m5d-vg-test '=== (nth 3 cursor) 2)
                     (m5d-vg-test '=== busy 0)
                     (m5d-vg-test '=== valid 0)))))

(defund s14-divider-zero-when-not-loading ()
 (let ((running (m5d-vg-all (list (s14-public-limit-term 1 (svex-var "service_rst_n"))
                                  (m5d-vg-contact "chip/service/n216_7")))))
  (s14-slow-projected-control-select running (s14-public-previous-term *s14-divider-zero-row*) 0)))

(make-event
 (b* ((guard (m5d-vg-test '=== (s14-divider-live-request-edge) 0))
      (actual (s14-public-risen-term *s14-divider-zero-row*))
      (want (s14-divider-zero-when-not-loading))
      (error (s14-slow-direct-error guard actual want))
      (masks *s14-cursor-slow-control-input-masks*)
      (proof (s14-snapshot-checked-region-certificate error masks)))
  (value
   `(defthmd s14-fitted-divider-zero-flag-holds-or-resets-outside-a-new-request
      (implies (and (s14-cursor-slow-control-inputs-known env)
                    (equal (svex-eval (m5d-vg-test '=== (s14-divider-live-request-edge) 0) env) 1))
        (equal (svex-eval (s14-public-risen-term *s14-divider-zero-row*) env)
               (svex-eval (s14-divider-zero-when-not-loading) env)))
      :hints (("Goal"
        :use ((:instance s14-native-verified-live-clock-word-agreement
                 (guard (m5d-vg-test '=== (s14-divider-live-request-edge) 0))
                 (actual (s14-public-risen-term *s14-divider-zero-row*))
                 (expected (s14-divider-zero-when-not-loading))
                 (bools *s14-cursor-slow-control-input-masks*) (proof ',proof)))
        :in-theory (union-theories '(s14-cursor-slow-control-inputs-known
                   (:e m5d-vg-test) (:e s14-divider-live-request-edge)
                   (:e s14-public-risen-term) (:e s14-divider-zero-when-not-loading)
                   (:e s14-slow-direct-error) (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p))
                 (theory 'minimal-theory))
        :do-not '(preprocess) :do-not-induct t))))))
