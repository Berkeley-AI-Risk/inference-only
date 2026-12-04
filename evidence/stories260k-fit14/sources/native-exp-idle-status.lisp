(in-package "SV")
(include-book "native-exp-actual-request-shadows" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defund s14-exp-raw-status-masks-known (prior)
  (and (4vec-boolmaskp
         (svex-env-lookup (s14-public-register-key '("core" "exponential" . "range_fault_o_5")) prior) 1)
       (4vec-boolmaskp
         (svex-env-lookup (s14-public-register-key '("core" "exponential" . "n217_6")) prior) 1)))

(defund s14-exp-no-request-released-guard ()
  (m5d-vg-all
    (list (m5d-vg-test '=== (s14-public-limit-term 1 (svex-var "service_rst_n")) 1)
          (m5d-vg-test '=== (s14-exp-shadow-released-request) 0))))

(local (defun s14-exp-prove-one-idle-status-shadow (contact theorem)
  (declare (xargs :mode :program))
  (let* ((term (s14-exp-checked-shadow-register contact))
         (guard (s14-exp-no-request-released-guard))
         (proof (s14-snapshot-checked-region-certificate
                  (s14-slow-direct-error guard term -1) *s14-native-cursor-small-mask*)))
    `(defthmd ,theorem
       (implies (and (equal (svex-eval (s14-exp-no-request-released-guard) env) 1)
                     (s14-native-cursor-small-mask-known env))
         (equal (svex-eval (s14-exp-checked-shadow-register ,contact) env) -1))
       :hints (("Goal"
         :use ((:instance s14-native-verified-live-clock-word-agreement
                  (guard (s14-exp-no-request-released-guard))
                  (actual (s14-exp-checked-shadow-register ,contact))
                  (expected -1) (bools *s14-native-cursor-small-mask*) (proof ',proof)))
         :in-theory (union-theories '(s14-native-cursor-small-mask-known
             (:e s14-exp-no-request-released-guard) (:e s14-exp-checked-shadow-register)
             (:e s14-slow-direct-error) (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p)
             svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
           (theory 'minimal-theory))
         :do-not '(preprocess) :do-not-induct t))))))

(make-event (value (s14-exp-prove-one-idle-status-shadow
                      "range_fault_o_5" 's14-idle-range-shadow-has-a-defined-projected-bit)))
(make-event (value (s14-exp-prove-one-idle-status-shadow
                      "n217_6" 's14-idle-result-shadow-has-a-defined-projected-bit)))

(local (defthmd s14-exp-reset-in-selected-parameter-environment
  (implies (bitp rst)
    (equal (svex-eval (s14-public-limit-term 1 (svex-var "service_rst_n"))
                      (s14-public-base-env rst rx params prior)) rst))
  :hints (("Goal" :in-theory (enable bitp svex-eval svexlist-eval svex-apply
                   s14-public-limit-term s14-public-base-env svex-env-lookup)))))

(local (defthmd s14-exp-reset-bit-in-the-native-base
  (implies (bitp rst)
    (equal (svex-eval (s14-public-limit-term 1 (svex-var "service_rst_n"))
                      (s14-public-native-base rst rx prior)) rst))
  :hints (("Goal"
    :use ((:instance s14-exp-reset-in-selected-parameter-environment (params (cadddr (s14-machine-tables)))))
    :in-theory (union-theories '(s14-public-native-base) (theory 'minimal-theory))
    :do-not-induct t))))

(local (defthmd s14-exp-idle-guard-uses-the-sampled-reset-and-request
  (implies (and (equal (svex-eval rst env) 1)
                (equal (svex-eval request env) 0))
    (equal (svex-eval (m5d-vg-all (list (m5d-vg-test '=== rst 1)
                                        (m5d-vg-test '=== request 0))) env) 1))
  :hints (("Goal" :in-theory (enable m5d-vg-all m5d-vg-test s14-public-limit-term
                    svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-bitand
                    4vec-concat bool->vec)))))

(local (defthmd s14-exp-real-released-idle-sample-enables-the-checked-guard
  (let ((env (s14-public-native-base 1 rx prior)))
    (implies (equal (svex-eval (s14-exp-native-next-request) env) 0)
      (equal (svex-eval (s14-exp-no-request-released-guard) env) 1)))
  :hints (("Goal"
    :use ((:instance s14-exp-reset-bit-in-the-native-base (rst 1))
          (:instance m5d-kv-specialization-respects-the-actual-native-parameter-environment
                     (term (s14-exp-native-next-request)))
          (:instance s14-exp-idle-guard-uses-the-sampled-reset-and-request
                     (rst (s14-public-limit-term 1 (svex-var "service_rst_n")))
                     (request (s14-exp-shadow-released-request))
                     (env (s14-public-native-base 1 rx prior))))
    :in-theory (union-theories '(s14-exp-no-request-released-guard s14-exp-shadow-released-request (:e bitp))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-exp-idle-one-bit-term-eval
   (equal (svex-eval (s14-public-limit-term 1 rhs) env)
          (4vec-concat 1 (svex-eval rhs env) 0))
   :hints (("Goal" :in-theory (e/d (s14-public-limit-term svex-eval-of-svex-call
                                    svexlist-eval svex-apply)
                                  (4vec-concat))))))

(local
 (defthmd s14-exp-idle-projection-is-the-low-bit-of-the-actual-next-register
   (let ((base (s14-public-native-base 1 rx prior))
         (name (list* "core" "exponential" contact)))
     (implies (bitp rx)
       (equal (svex-eval (m5d-kv-specialize (s14-public-risen-term (list nil name 1))) base)
              (4vec-concat 1
                  (svex-env-lookup (s14-public-register-key name)
                                   (s14-public-native-high prior 1 rx)) 0))))
   :hints (("Goal"
     :use ((:instance m5d-kv-specialization-respects-the-actual-native-parameter-environment
               (term (s14-public-risen-term
                       (list nil (list* "core" "exponential" contact) 1))))
           (:instance s14-public-fitted-register-on-the-real-rising-edge
              (rst 1) (name (list* "core" "exponential" contact))))
     :in-theory (union-theories '(s14-public-risen-term car-cons cdr-cons
                   (:e bitp) s14-exp-idle-one-bit-term-eval)
                (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-exp-idle-typed-one-bit-projection-checks-its-raw-mask
   (implies (unsigned-byte-p 1 (4vec-concat 1 raw 0))
     (4vec-boolmaskp raw 1))
   :hints (("Goal" :in-theory (enable 4vec-boolmaskp 4vec-concat 4vec
                     4vec->upper 4vec->lower 2vec-p 2vec->val unsigned-byte-p integer-range-p))
           (bitops::logbitp-reasoning))))

(local
 (defthmd s14-exp-idle-qualified-shadow-types-the-actual-low-status-bit
   (let* ((base (s14-public-native-base 1 rx prior))
          (name (list* "core" "exponential" contact))
          (raw (svex-env-lookup (s14-public-register-key name)
                               (s14-public-native-high prior 1 rx))))
     (implies (and (bitp rx)
                   (equal (svex-eval (s14-exp-checked-shadow-register contact) base) -1))
       (4vec-boolmaskp raw 1)))
   :hints (("Goal"
     :use (s14-exp-idle-projection-is-the-low-bit-of-the-actual-next-register
           (:instance s14-public-symbolic-unsigned-check-is-the-integer-type
             (w 1) (term (m5d-kv-specialize
                (s14-public-risen-term (list nil (list* "core" "exponential" contact) 1))))
             (env (s14-public-native-base 1 rx prior)))
           (:instance s14-exp-idle-typed-one-bit-projection-checks-its-raw-mask
              (raw (svex-env-lookup (s14-public-register-key (list* "core" "exponential" contact))
                                    (s14-public-native-high prior 1 rx)))))
     :in-theory (union-theories '(s14-exp-checked-shadow-register (:e natp) (:e equal) (:e member-equal))
                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-released-unrequested-exp-edge-preserves-both-raw-status-masks
  (let ((base (s14-public-native-base 1 rx prior)))
    (implies (and (bitp rx) (equal (svex-eval (s14-exp-native-next-request) base) 0)
                  (s14-native-cursor-small-mask-known base))
      (s14-exp-raw-status-masks-known (s14-public-native-high prior 1 rx))))
  :hints (("Goal"
    :use (s14-exp-real-released-idle-sample-enables-the-checked-guard
          (:instance s14-idle-range-shadow-has-a-defined-projected-bit (env (s14-public-native-base 1 rx prior)))
          (:instance s14-idle-result-shadow-has-a-defined-projected-bit (env (s14-public-native-base 1 rx prior)))
          (:instance s14-exp-idle-qualified-shadow-types-the-actual-low-status-bit (contact "range_fault_o_5"))
          (:instance s14-exp-idle-qualified-shadow-types-the-actual-low-status-bit (contact "n217_6")))
    :in-theory (union-theories '(s14-exp-raw-status-masks-known car-cons cdr-cons) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
