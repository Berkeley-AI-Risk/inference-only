(in-package "SV")
(include-book "native-exp-legal-response-state" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-exp-selected-operand-mask" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-exp-operand-response" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(defthmd s14-real-exp-safety-needs-only-a-defined-fetched-operand-on-the-request-clock
 (let* ((env (s14-public-native-base rst rx prior))
        (request (svex-eval (s14-exp-native-next-request) env)))
  (implies (and (bitp rst) (bitp rx) (bitp request)
                (s14-native-legal-control-statep prior)
                (s14-native-non-exp-cursor-status-state-known prior)
                (s14-exp-physical-response-range-safe prior)
                (implies (equal request 1)
                         (integerp (s14-scalar-actual-word :a t prior))))
    (s14-exp-physical-response-range-safe (s14-public-native-high prior rst rx))))
 :hints (("Goal"
    :use (s14-previous-exp-response-safety-clears-the-actual-next-range-fault
          s14-real-exp-response-valid-is-the-preceding-qualified-request
          s14-the-real-exp-response-is-valid-and-positive-or-endpoint-from-only-the-selected-operand
          s14-physical-exp-request-needs-only-a-defined-selected-operand-and-old-controls)
    :in-theory (union-theories '(s14-exp-physical-response-range-safe bitp
                (:e m5d-vg-status-bit) (:e s14-public-previous-term) (:e member-equal))
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
