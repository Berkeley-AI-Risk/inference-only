(in-package "SV")
(include-book "native-exp-response-route-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-slow-clock-record" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(local
 (defthmd s14-exp-clock-compares-the-real-value-bit
  (equal (svex-eval (m5d-vg-test '=== a b) env)
         (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
  :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval
                                     svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))

(local
 (defthmd s14-exp-clock-and-of-two-bits
  (implies (and (bitp (svex-eval a env)) (bitp (svex-eval b env)))
   (equal (svex-eval (svex-call 'bitand (list a b)) env)
          (if (and (equal (svex-eval a env) 1) (equal (svex-eval b env) 1)) 1 0)))
  :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-bitand bitp)))))

(local
 (defthmd s14-exp-clock-request-samples-six-explicit-conditions
  (b* ((cursor (m5d-vg-prior-terms *m5d-vg-cursor-fields*)))
   (equal (svex-eval (s14-exp-native-next-request) env)
    (if (and (equal (svex-eval (s14-public-limit-term 1 (svex-var "service_rst_n")) env) 1)
             (equal (svex-eval (m5d-vg-contact "chip/service/n216_7") env) 1)
             (equal (svex-eval (car cursor) env) 1)
             (equal (svex-eval (cadr cursor) env) 0)
             (equal (svex-eval (nth 3 cursor) env) 1)
             (equal (svex-eval (car (m5d-vg-decoder)) env) 2))
       1 0)))
  :hints (("Goal"
    :in-theory (union-theories '(s14-exp-native-next-request m5d-vg-all
          s14-exp-clock-compares-the-real-value-bit s14-exp-clock-and-of-two-bits
          bitp svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)
          (:e endp) (:e equal) car-cons cdr-cons) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-exp-clock-samples-the-real-reset
   (implies (bitp rst)
      (equal (svex-eval (s14-public-limit-term 1 (svex-var "service_rst_n"))
                        (s14-public-base-env rst rx params prior)) rst))
   :hints (("Goal" :in-theory (enable bitp svex-eval svexlist-eval svex-apply
                    s14-public-limit-term s14-public-base-env svex-env-lookup)))))

(local
 (defthmd s14-exp-clock-samples-the-real-permit
   (equal (svex-eval (m5d-vg-contact "chip/service/n216_7") (s14-public-native-base rst rx prior))
          (s14-public-real-permit prior rst rx))
   :hints (("Goal"
     :use ((:instance m5d-vg-probe-is-the-real-low-half-clock-contact (name "chip/service/n216_7")))
     :in-theory (union-theories '(s14-public-real-permit s14-public-native-pre
                 s14-native-observed-rise acl2::mv-nth (:e acl2::mv-nth) (:e zp)
                 (:e s14-machine-tables) (:e svex-lookup) (:e car) (:e cdr) car-cons cdr-cons)
              (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-exp-literal-code-decodes-only-the-exp-operation
   (equal (equal (s14-op-code op *s14-operation-order*) 2) (equal op :lut))
   :hints (("Goal" :in-theory (enable s14-op-code)))))

(defthmd s14-the-raised-exp-request-is-exactly-the-original-age-one-live-exp-clock
 (let ((env (s14-public-native-base rst rx prior))
       (view (m5d-vg-cursor-view prior)))
   (implies (and (bitp rst) (equal (cadr view) 0)
                 (implies (equal (car view) 1)
                  (acl2::m5d-hardware-coordinate-p (nth 2 view) (nth 7 view) (nth 8 view) (nth 9 view))))
      (equal (svex-eval (s14-exp-native-next-request) env)
             (if (and (equal rst 1) (equal (s14-public-real-permit prior rst rx) 1)
                      (equal (nth 3 view) 1)
                      (equal (car view) 1)
                      (equal (acl2::m5d-clock-source-op (nth 2 view) (nth 7 view) (nth 8 view)) :lut)) 1 0))))
 :hints (("Goal"
  :use ((:instance s14-exp-clock-request-samples-six-explicit-conditions (env (s14-public-native-base rst rx prior)))
        (:instance s14-exp-clock-samples-the-real-reset (params (cadddr (s14-machine-tables))))
        s14-exp-clock-samples-the-real-permit
        s14-current-busy-fault-and-age-terms-read-the-delay-registers
        s14-actual-active-op-decode-selects-the-original-m1-source-operation)
  :in-theory (union-theories '(s14-public-native-base
               s14-exp-literal-code-decodes-only-the-exp-operation
               (:e bitp) (:e nth) (:e car) (:e cdr) (:e len) (:e <) (:e natp)
               (:e consp) car-cons cdr-cons) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))
