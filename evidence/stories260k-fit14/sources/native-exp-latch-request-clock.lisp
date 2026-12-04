(in-package "SV")
(include-book "native-exp-latch-invariant" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-exp-operand-request-meaning" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-exp-boolean-case-equality-is-always-defined
   (bitp (svex-eval (m5d-vg-test '=== x y) env))
   :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term
                                    svex-eval svexlist-eval svex-apply 4vec-===
                                    4vec-equiv 4vec-concat bool->vec)))))

(local
 (defthmd s14-exp-boolean-ands-of-two-defined-bits
   (implies (and (bitp (svex-eval x env)) (bitp (svex-eval y env)))
     (bitp (svex-eval (svex-call 'bitand (list x y)) env)))
   :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply
                                    4vec-bitand bitp)))))

(defthmd s14-physical-exp-request-expression-is-binary-for-any-prior-values
  (bitp (svex-eval (s14-exp-native-next-request) env))
  :hints (("Goal"
    :in-theory (union-theories '(s14-exp-native-next-request m5d-vg-all
         s14-exp-boolean-case-equality-is-always-defined s14-exp-boolean-ands-of-two-defined-bits
         (:e endp) (:e equal) (:e bitp) car-cons cdr-cons
         svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-exp-previous-one-bit-field-is-the-actual-limited-register
   (equal (svex-eval (s14-public-previous-term (list label name 1)) sequential)
          (4vec-concat 1 (svex-env-lookup (s14-public-register-key name) sequential) 0))
   :hints (("Goal"
     :in-theory (e/d (s14-public-previous-term s14-public-limit-term svex-eval
                      svex-env-fastlookup svexlist-eval svex-apply)
                     (4vec-concat))))))

(local
 (defthmd s14-exp-latch-physical-flag-projections-agree-with-the-selected-response
   (and (equal (svex-eval (s14-public-previous-term *s14-exp-valid-native-row*) sequential)
               (s14-physical-exp-response-valid-word sequential))
        (equal (svex-eval (s14-public-previous-term '("exponential-endpoint" ("core" . "endpoint_select_q") 1)) sequential)
               (s14-physical-exp-endpoint-word sequential)))
   :hints (("Goal"
     :use ((:instance s14-exp-previous-one-bit-field-is-the-actual-limited-register
              (label "exponential-valid") (name '("core" . "exp_valid")))
           (:instance s14-exp-previous-one-bit-field-is-the-actual-limited-register
              (label "exponential-endpoint") (name '("core" . "endpoint_select_q"))))
     :in-theory (union-theories '(s14-physical-exp-response-valid-word s14-physical-exp-endpoint-word)
                  (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-typed-selected-exp-request-preserves-every-physical-latch-value-type
  (let* ((base (s14-public-native-base rst rx prior))
         (request (svex-eval (s14-exp-native-next-request) base))
         (next (s14-public-native-high prior rst rx)))
    (implies (and (bitp rst) (bitp rx) (natp lane) (< lane 8)
                  (s14-native-legal-control-statep prior)
                  (s14-native-non-exp-cursor-status-state-known prior)
                  (integerp (s14-exp-latch-word lane prior))
                  (implies (equal request 1)
                    (svex-env-boolmasks-ok base *s14-exp-operand-prior-masks*)))
      (integerp (s14-exp-latch-word lane next))))
  :hints (("Goal"
    :use (s14-real-exp-response-valid-is-the-preceding-qualified-request
          s14-real-exp-request-is-typed-when-the-actual-fetched-operand-is-known
          (:instance s14-exp-latch-physical-flag-projections-agree-with-the-selected-response
               (sequential (s14-public-native-high prior rst rx)))
          (:instance s14-physical-exp-request-expression-is-binary-for-any-prior-values
               (env (s14-public-native-base rst rx prior)))
          s14-each-exp-latch-stays-binary-under-the-three-physical-response-cases)
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)))
