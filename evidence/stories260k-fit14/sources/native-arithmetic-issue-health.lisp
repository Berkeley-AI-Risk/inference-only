(in-package "SV")

(include-book "native-iterative-readiness" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-cursor-engine-health" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local (acl2::set-slow-alist-action nil))

(local
 (defthmd s14-the-fitted-health-opcodes-identify-the-three-original-engine-classes
   (let ((code (s14-op-code op *s14-operation-order*)))
     (and (equal (equal code 2) (equal op :lut))
          (equal (equal code 9) (equal op :div))
          (equal (equal code 11) (equal op :isqrt))))
   :hints (("Goal"
     :in-theory (union-theories '(s14-op-code car-cons cdr-cons (:e endp) (:e binary-+) (:e equal))
                                (theory 'minimal-theory))
     :do-not-induct t))))

; The physical age and the decoded original operation gate every health
; clause. A short operation at age two or 127 has no selected engine there.
; The EXP response is inspected at issue only, including if age 127 is
; supplied outside the original EXP schedule.
(defthmd s14-unselected-fitted-engine-clauses-are-true-on-the-actual-cursor
  (let* ((view (m5d-vg-cursor-view prior))
         (pc (nth 2 view)) (age (nth 3 view))
         (ell (nth 7 view)) (pos (nth 8 view)) (limit (nth 9 view))
         (op (acl2::m5d-clock-source-op pc ell pos)))
    (implies (and (acl2::m5d-hardware-coordinate-p pc ell pos limit)
                  (not (and (equal age 2) (member-equal op '(:div :isqrt :lut))))
                  (not (and (equal age 127) (member-equal op '(:div :isqrt)))))
      (m5d-vg-healthy-contacts prior rx)))
  :hints (("Goal"
    :use (s14-delayed-physical-engine-status-clauses-imply-the-cursor-health-guard
          (:instance s14-actual-active-op-decode-selects-the-original-m1-source-operation (rst 1))
          (:instance s14-current-busy-fault-and-age-terms-read-the-delay-registers (rst 1))
          (:instance s14-the-fitted-health-opcodes-identify-the-three-original-engine-classes
             (op (acl2::m5d-clock-source-op (nth 2 (m5d-vg-cursor-view prior))
                   (nth 7 (m5d-vg-cursor-view prior)) (nth 8 (m5d-vg-cursor-view prior))))))
    :in-theory (union-theories '(s14-cursor-physical-engine-health s14-cursor-engine-health-clauses
          (:e m5d-vg-prior-terms) (:e m5d-vg-decoder) (:e m5d-vg-status-bit)
          (:e car) (:e cdr) (:e nth) (:e equal) member-equal
          (:e member-equal) (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-arithmetic-request-compares-the-delayed-value
   (equal (svex-eval (m5d-vg-test '=== a b) env)
          (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
   :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval
                                     svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))

(local
 (defthmd s14-arithmetic-request-and-with-a-known-bit
   (implies (bitp (svex-eval b env))
     (equal (svex-eval (svex-call 'bitand (list a b)) env)
            (if (equal (svex-eval b env) 1) (4vec-bitand (svex-eval a env) 1) 0)))
   :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply bitp
                                     4vec-bitand 3vec-bitand 4vec 4vec->upper 4vec->lower)))))

(local
 (defthmd s14-arithmetic-request-and-of-known-bits
   (implies (and (bitp (svex-eval a env)) (bitp (svex-eval b env)))
     (equal (svex-eval (svex-call 'bitand (list a b)) env)
            (if (and (equal (svex-eval a env) 1) (equal (svex-eval b env) 1)) 1 0)))
   :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply bitp 4vec-bitand)))))

(local
 (defthmd s14-arithmetic-request-zero-companion-clears-an-unknown-word
   (equal (4vec-bitand x 0) 0)
   :hints (("Goal" :in-theory (enable 4vec-bitand 3vec-bitand 4vec 4vec->upper 4vec->lower
                                    3vec-fix)))))

(local
 (defthmd s14-a-raised-divider-request-requires-all-its-delayed-guards
   (let ((cursor (m5d-vg-prior-terms *m5d-vg-cursor-fields*)))
     (implies (equal (svex-eval (s14-divider-live-request-edge) env) 1)
       (and (equal (svex-eval (car cursor) env) 1)
            (equal (svex-eval (cadr cursor) env) 0)
            (equal (svex-eval (car (m5d-vg-decoder)) env) 9)
            (equal (svex-eval (nth 3 cursor) env) 2))))
   :hints (("Goal"
     :in-theory (union-theories '(s14-divider-live-request-edge m5d-vg-all
          s14-arithmetic-request-compares-the-delayed-value
          s14-arithmetic-request-and-of-known-bits s14-arithmetic-request-and-with-a-known-bit
          s14-arithmetic-request-zero-companion-clears-an-unknown-word
          bitp svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)
          (:e endp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-a-live-divider-request-is-at-the-original-age-two-cursor
  (let* ((view (m5d-vg-cursor-view prior))
         (env (s14-public-native-base rst rx prior)))
    (implies (equal (svex-eval (s14-divider-live-request-edge) env) 1)
      (and (equal (car view) 1)
           (equal (cadr view) 0)
           (equal (nth 3 view) 2)
           (implies (acl2::m5d-hardware-coordinate-p
                       (nth 2 view) (nth 7 view) (nth 8 view) (nth 9 view))
             (equal (acl2::m5d-clock-source-op (nth 2 view) (nth 7 view) (nth 8 view))
                    :div)))))
  :hints (("Goal"
    :use ((:instance s14-a-raised-divider-request-requires-all-its-delayed-guards
                     (env (s14-public-native-base rst rx prior)))
          s14-current-busy-fault-and-age-terms-read-the-delay-registers
          s14-actual-active-op-decode-selects-the-original-m1-source-operation
          (:instance s14-the-fitted-health-opcodes-identify-the-three-original-engine-classes
             (op (acl2::m5d-clock-source-op (nth 2 (m5d-vg-cursor-view prior))
                   (nth 7 (m5d-vg-cursor-view prior)) (nth 8 (m5d-vg-cursor-view prior))))))
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-arithmetic-divider-request-uses-the-real-reset-and-permit
   (let ((reset (s14-public-limit-term 1 (svex-var "service_rst_n")))
         (permit (m5d-vg-contact "chip/service/n216_7")))
     (implies (and (bitp (svex-eval reset env)) (bitp (svex-eval permit env))
                   (equal (svex-eval (s14-divider-live-request-edge) env) 1))
       (and (equal (svex-eval reset env) 1) (equal (svex-eval permit env) 1))))
   :hints (("Goal"
     :in-theory (union-theories '(s14-divider-live-request-edge m5d-vg-all
          s14-arithmetic-request-compares-the-delayed-value
          s14-arithmetic-request-and-of-known-bits bitp svex-eval-of-quoted
          (:e svex-kind) (:e svex-quote->val) (:e endp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-arithmetic-request-reset-evaluates-to-the-actual-pin
   (implies (bitp rst)
     (equal (svex-eval (s14-public-limit-term 1 (svex-var "service_rst_n"))
                      (s14-public-base-env rst rx params prior))
            rst))
   :hints (("Goal"
     :in-theory (enable bitp svex-eval svexlist-eval svex-apply s14-public-limit-term
                        s14-public-base-env svex-env-lookup)))))

(defthm s14-real-divider-load-on-binary-permit-requires-released-service
  (let ((env (s14-public-native-base rst rx prior))
        (permit (s14-public-real-permit prior rst rx)))
    (implies (and (bitp rst) (bitp permit)
                  (equal (svex-eval (s14-divider-live-request-edge) env) 1))
      (and (equal rst 1) (equal permit 1))))
  :rule-classes nil
  :hints (("Goal"
    :use ((:instance s14-arithmetic-divider-request-uses-the-real-reset-and-permit
                     (env (s14-public-native-base rst rx prior)))
          (:instance s14-arithmetic-request-reset-evaluates-to-the-actual-pin
                     (params (cadddr (s14-machine-tables))))
          (:instance m5d-vg-probe-is-the-real-low-half-clock-contact
                     (name "chip/service/n216_7")))
    :in-theory (union-theories '(s14-public-native-base s14-public-real-permit
          s14-public-native-pre s14-native-observed-rise s14-half-clock-has-pair-shape
          acl2::mv-nth (:e acl2::mv-nth) (:e zp) (:e binary-+)
          (:e s14-machine-tables) (:e svex-lookup) (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
