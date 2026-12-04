(in-package "SV")
(include-book "native-slow-clock-fields" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(local
 (defthmd s14-slow-register-packet-reset-pin-is-the-sampled-reset
   (implies (bitp rst)
      (equal (svex-eval (s14-public-limit-term 1 (svex-var "service_rst_n"))
                        (s14-public-base-env rst rx params prior)) rst))
   :hints (("Goal" :in-theory (enable bitp svex-eval svexlist-eval svex-apply
                    s14-public-limit-term s14-public-base-env svex-env-lookup)))))

(local
 (defthmd s14-slow-register-packet-permit-is-the-real-physical-permit
   (equal (svex-eval (m5d-vg-contact "chip/service/n216_7") (s14-public-native-base rst rx prior))
          (s14-public-real-permit prior rst rx))
   :hints (("Goal"
     :use ((:instance m5d-vg-probe-is-the-real-low-half-clock-contact (name "chip/service/n216_7")))
     :in-theory (union-theories '(s14-public-real-permit s14-public-native-pre
                 s14-native-observed-rise acl2::mv-nth (:e acl2::mv-nth) (:e zp)
                 (:e s14-machine-tables) (:e svex-lookup) (:e car) (:e cdr) car-cons cdr-cons)
              (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defund s14-slow-sampled-argument-record (rootp rst rx prior)
  (b* ((view (m5d-vg-cursor-view prior))
       (controls (s14-fitted-slow-control-view rootp prior)))
    (list (cons "reset" rst)
          (cons "permit" (s14-public-real-permit prior rst rx))
          (cons "live" (if (acl2::m5d-slow-engine-selected (if rootp :isqrt :div) view) 1 0))
          (cons "age" (nth 3 view))
          (cons "busy" (nth 0 controls))
          (cons "valid" (nth 1 controls))
          (cons "iteration" (nth 2 controls)))))

(local
 (defthmd s14-slow-control-map-evaluates-seven-named-values
   (let* ((view (m5d-vg-prior-terms *m5d-vg-cursor-fields*))
          (cv (s14-fitted-slow-control-view rootp env)))
     (equal (s14-slow-clock-argument-environment rootp env)
            (list (cons "reset" (svex-eval (s14-public-limit-term 1 (svex-var "service_rst_n")) env))
                  (cons "permit" (svex-eval (m5d-vg-contact "chip/service/n216_7") env))
                  (cons "live" (svex-eval (s14-iterative-current-live-term rootp) env))
                  (cons "age" (svex-eval (nth 3 view) env))
                  (cons "busy" (nth 0 cv)) (cons "valid" (nth 1 cv)) (cons "iteration" (nth 2 cv)))))
   :hints (("Goal"
     :in-theory (union-theories '(s14-slow-clock-argument-environment s14-slow-clock-control-map
                s14-iterative-current-live-term s14-fitted-slow-control-view svex-alist-eval
                nth car-cons cdr-cons (:e consp) (:e endp) (:e svar-fix) (:e svar-p)
                (:e zp) (:e binary-+) (:e car) (:e cdr))
           (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-actual-iterative-transition-arguments-are-the-real-pins-and-prior-words
  (let ((view (m5d-vg-cursor-view prior)))
    (implies (and (booleanp rootp) (bitp rst) (equal (nth 1 view) 0)
                 (implies (equal (car view) 1)
                   (acl2::m5d-hardware-coordinate-p (nth 2 view) (nth 7 view) (nth 8 view) (nth 9 view))))
      (equal (s14-slow-clock-argument-environment rootp (s14-public-native-base rst rx prior))
             (s14-slow-sampled-argument-record rootp rst rx prior))))
  :hints (("Goal"
    :use ((:instance s14-slow-control-map-evaluates-seven-named-values
                           (env (s14-public-native-base rst rx prior)))
          (:instance s14-slow-register-packet-reset-pin-is-the-sampled-reset
                           (params (cadddr (s14-machine-tables))))
          s14-slow-register-packet-permit-is-the-real-physical-permit
          s14-current-busy-fault-and-age-terms-read-the-delay-registers
          s14-actual-selected-iterative-request-uses-the-current-original-cursor
          s14-iterative-argument-view-is-the-actual-prior-busy-valid-and-count)
    :in-theory (union-theories '(s14-slow-sampled-argument-record s14-public-native-base)
                    (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
