(in-package "SV")
(include-book "native-exp-response-next-sample" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-exp-range-control" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(defund s14-exp-physical-response-range-safe (prior)
 (b* ((valid (svex-eval (m5d-vg-status-bit "exp_valid") prior))
      (range (svex-eval (m5d-vg-status-bit "exp_range") prior))
      (endpoint (svex-eval (m5d-vg-status-bit "endpoint_select_q") prior))
      (word (svex-eval (m5d-vg-pack (m5d-vg-exp-contacts 31)) prior)))
   (and (equal range 0)
       (or (equal valid 0)
           (and (equal valid 1)
                (or (equal endpoint 1)
                    (and (equal endpoint 0) (posp word) (<= word 1073741824))))))))

(local
 (defthmd s14-exp-range-state-tests-are-physical-equalities
  (equal (svex-eval (m5d-vg-test '=== a b) env)
         (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
  :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval
                      svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))

(local
 (defthmd s14-exp-range-state-compares-the-known-table-word
  (implies (and (integerp (svex-eval a env)) (integerp (svex-eval b env)))
   (equal (svex-eval (m5d-vg-test '< a b) env)
          (if (< (svex-eval a env) (svex-eval b env)) 1 0)))
  :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval
                    svex-apply 4vec-< 2vec-p 2vec->val 4vec->upper 4vec->lower 4vec-concat bool->vec)))))

(local
 (defthmd s14-exp-range-state-ands-one-bit-tests
  (implies (and (bitp (svex-eval a env)) (bitp (svex-eval b env)))
   (equal (svex-eval (svex-call 'bitand (list a b)) env)
          (if (and (equal (svex-eval a env) 1) (equal (svex-eval b env) 1)) 1 0)))
  :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-bitand bitp)))))

(local
 (defthmd s14-exp-range-state-selects-on-a-physical-bit
  (implies (bitp (svex-eval flag env))
   (equal (svex-eval (svex-call '? (list flag yes no)) env)
          (if (equal (svex-eval flag env) 1) (svex-eval yes env) (svex-eval no env))))
  :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-? 3vec-? bitp)))))

(local
 (defthmd s14-exp-range-state-satisfies-the-fitted-symbolic-guard
  (implies (s14-exp-physical-response-range-safe env)
       (equal (svex-eval (s14-exp-native-no-range-violation-before-this-edge) env) 1))
  :hints (("Goal"
    :in-theory (union-theories '(s14-exp-physical-response-range-safe
                       s14-exp-native-no-range-violation-before-this-edge s14-exp-native-prior-word-is-legal
                       m5d-vg-all s14-exp-range-state-tests-are-physical-equalities
                       s14-exp-range-state-compares-the-known-table-word
                       s14-exp-range-state-ands-one-bit-tests
                       s14-exp-range-state-selects-on-a-physical-bit
                       svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)
                       (:e endp) (:e equal) (:e bitp) bitp posp car-cons cdr-cons)
                   (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-previous-exp-response-safety-clears-the-actual-next-range-fault
 (implies (and (bitp rst) (bitp rx)
               (s14-native-legal-control-statep prior)
               (s14-native-non-exp-cursor-status-state-known prior)
               (s14-exp-physical-response-range-safe prior))
  (equal (svex-eval (m5d-vg-status-bit "exp_range") (s14-public-native-high prior rst rx)) 0))
 :hints (("Goal"
    :use ((:instance s14-exp-range-state-satisfies-the-fitted-symbolic-guard
                     (env (s14-public-native-base rst rx prior)))
          (:instance s14-real-exp-valid-range-and-endpoint-flags-use-the-same-register-with-either-next-pin (field "exp_valid"))
          (:instance s14-real-exp-valid-range-and-endpoint-flags-use-the-same-register-with-either-next-pin (field "exp_range"))
          (:instance s14-real-exp-valid-range-and-endpoint-flags-use-the-same-register-with-either-next-pin (field "endpoint_select_q"))
          s14-real-exp-response-word-is-identical-with-either-following-pin
          s14-actual-exp-sticky-fault-stays-clear-after-a-qualified-legal-response)
    :in-theory (union-theories '(s14-exp-physical-response-range-safe (:e m5d-vg-status-bit) (:e s14-public-previous-term) (:e member-equal))
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-every-actual-exp-clock-preserves-the-physical-response-safety
 (let* ((env (s14-public-native-base rst rx prior))
        (request (svex-eval (s14-exp-native-next-request) env)))
  (implies (and (bitp rst) (bitp rx) (bitp request)
                (s14-native-legal-control-statep prior)
                (s14-native-non-exp-cursor-status-state-known prior)
                (s14-exp-physical-response-range-safe prior)
                (implies (equal request 1)
                         (svex-env-boolmasks-ok env *s14-exp-fitted-index-type-masks*)))
    (s14-exp-physical-response-range-safe (s14-public-native-high prior rst rx))))
 :hints (("Goal"
    :use (s14-previous-exp-response-safety-clears-the-actual-next-range-fault
          s14-real-exp-response-valid-is-the-preceding-qualified-request
          s14-the-real-exp-response-is-valid-and-has-either-the-endpoint-or-the-positive-fitted-rom-word)
    :in-theory (union-theories '(s14-exp-physical-response-range-safe bitp
                (:e m5d-vg-status-bit) (:e s14-public-previous-term) (:e member-equal))
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
