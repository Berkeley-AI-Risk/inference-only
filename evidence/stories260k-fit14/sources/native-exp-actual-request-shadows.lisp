(in-package "SV")
(include-book "native-exp-request-shadow-masks" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))

(local
 (defthmd s14-exp-shadow-one-bit-term-eval
   (equal (svex-eval (s14-public-limit-term 1 rhs) env)
          (4vec-concat 1 (svex-eval rhs env) 0))
   :hints (("Goal" :in-theory (e/d (s14-public-limit-term svex-eval-of-svex-call
                                    svexlist-eval svex-apply)
                                  (4vec-concat))))))

(local
 (defthmd s14-exp-shadow-projection-is-the-low-bit-of-the-actual-next-register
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
                   (:e bitp) s14-exp-shadow-one-bit-term-eval)
                (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-typed-physical-one-bit-projection-checks-its-raw-mask
   (implies (unsigned-byte-p 1 (4vec-concat 1 raw 0))
     (4vec-boolmaskp raw 1))
   :hints (("Goal" :in-theory (enable 4vec-boolmaskp 4vec-concat 4vec
                     4vec->upper 4vec->lower 2vec-p 2vec->val unsigned-byte-p integer-range-p))
           (bitops::logbitp-reasoning))))

(local
 (defthmd s14-exp-a-checked-shadow-qualifies-its-actual-next-bit
   (let* ((base (s14-public-native-base 1 rx prior))
          (name (list* "core" "exponential" contact))
          (raw (svex-env-lookup (s14-public-register-key name)
                               (s14-public-native-high prior 1 rx))))
     (implies (and (bitp rx)
                   (equal (svex-eval (s14-exp-checked-shadow-register contact) base) -1))
       (4vec-boolmaskp raw 1)))
   :hints (("Goal"
     :use (s14-exp-shadow-projection-is-the-low-bit-of-the-actual-next-register
           (:instance s14-public-symbolic-unsigned-check-is-the-integer-type
             (w 1) (term (m5d-kv-specialize
                (s14-public-risen-term (list nil (list* "core" "exponential" contact) 1))))
             (env (s14-public-native-base 1 rx prior)))
           (:instance s14-typed-physical-one-bit-projection-checks-its-raw-mask
              (raw (svex-env-lookup (s14-public-register-key (list* "core" "exponential" contact))
                                    (s14-public-native-high prior 1 rx)))))
     :in-theory (union-theories '(s14-exp-checked-shadow-register (:e natp) (:e equal) (:e member-equal))
                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-real-qualified-exp-request-establishes-both-raw-status-masks
  (let* ((base (s14-public-native-base 1 rx prior))
         (next (s14-public-native-high prior 1 rx)))
    (implies (and (bitp rx) (equal (svex-eval (s14-exp-native-next-request) base) 1)
                  (svex-env-boolmasks-ok base *s14-exp-request-shadow-input-masks*))
       (and (4vec-boolmaskp
             (svex-env-lookup (s14-public-register-key '("core" "exponential" . "range_fault_o_5")) next) 1)
            (4vec-boolmaskp
             (svex-env-lookup (s14-public-register-key '("core" "exponential" . "n217_6")) next) 1))))
  :hints (("Goal"
    :use ((:instance m5d-kv-specialization-respects-the-actual-native-parameter-environment
               (term (s14-exp-native-next-request)))
          (:instance s14-request-types-the-real-exp-range-shadow
             (env (s14-public-native-base 1 rx prior)))
          (:instance s14-request-types-the-real-exp-result-shadow
             (env (s14-public-native-base 1 rx prior)))
          (:instance s14-exp-a-checked-shadow-qualifies-its-actual-next-bit (contact "range_fault_o_5"))
          (:instance s14-exp-a-checked-shadow-qualifies-its-actual-next-bit (contact "n217_6")))
    :in-theory (union-theories '(s14-exp-shadow-released-request)
                  (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
