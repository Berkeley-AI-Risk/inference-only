(in-package "SV")
(include-book "native-exp-request-meaning" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-exp-response-value" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-exp-operand-request-meaning" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable s14-machine-tables (:e s14-machine-tables)
                  s14-fitted-exp-memory-input-term (:e s14-fitted-exp-memory-input-term)
                  s14-exp-native-lane-transfer-enabled s14-exp-native-rise-expression-env
                  m5d-vg-pack (:e m5d-vg-pack) m5d-vg-exp-contacts (:e m5d-vg-exp-contacts)
                  s14-exp-native-sampled-address s14-public-native-high s14-public-native-base (tau-system))))

(include-book "native-exp-response-route-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-exp-operand-lane-has-its-authenticated-port-driver
  (implies (and (natp lane) (< lane 8))
     (s14-fitted-exp-memory-input-term lane))
  :hints (("Goal"
    :cases ((equal lane 0) (equal lane 1) (equal lane 2) (equal lane 3)
            (equal lane 4) (equal lane 5) (equal lane 6) (equal lane 7))
    :in-theory (union-theories '(natp (:e s14-fitted-exp-memory-input-term))
                    (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-real-operand-typed-nonendpoint-request-enables-every-lookup-lane
  (let ((base (s14-public-native-base rst rx prior))
        (high (s14-public-native-high prior rst rx))
        (rise (s14-exp-native-rise-expression-env prior rst rx)))
    (implies (and (natp lane) (natp n) (<= (+ lane n) 8) (bitp rst) (bitp rx)
                  (svex-env-boolmasks-ok base *s14-exp-operand-prior-masks*)
                  (equal (svex-eval (s14-exp-native-next-request) base) 1)
                  (equal (svex-eval (s14-public-previous-term *s14-native-exp-endpoint-row*) high) 0))
      (s14-exp-native-all-lanes-sample lane n rise)))
  :hints (("Goal"
     :induct (s14-exp-native-observed-lane-values lane n (s14-public-native-high prior rst rx))
     :in-theory (union-theories '((:induction s14-exp-native-observed-lane-values)
                          s14-exp-native-all-lanes-sample zp natp
                          (:e equal) (:e zp) (:e not) (:e bitp) (:e binary-+))
                    (theory 'minimal-theory)))
    ("Subgoal *1/2"
     :use (s14-exp-operand-lane-has-its-authenticated-port-driver
           s14-real-exp-request-is-typed-when-the-actual-fetched-operand-is-known)
     :do-not '(preprocess))))

(defthmd s14-the-real-exp-response-is-valid-and-positive-or-endpoint-from-only-the-selected-operand
 (let* ((base (s14-public-native-base rst rx prior))
        (high (s14-public-native-high prior rst rx))
        (endpoint (svex-eval (s14-public-previous-term *s14-native-exp-endpoint-row*) high))
        (word (svex-eval (m5d-vg-pack (m5d-vg-exp-contacts 31)) high)))
   (implies (and (bitp rst) (bitp rx)
                 (s14-native-legal-control-statep prior) (s14-native-non-exp-cursor-status-state-known prior)
                 (svex-env-boolmasks-ok base *s14-exp-operand-prior-masks*)
                 (equal (svex-eval (s14-exp-native-next-request) base) 1))
     (and (equal (svex-eval (s14-public-previous-term *s14-exp-valid-native-row*) high) 1)
          (or (equal endpoint 1)
              (and (equal endpoint 0) (posp word) (<= word 1073741824))))))
 :hints (("Goal"
    :use ((:instance s14-real-exp-request-is-typed-when-the-actual-fetched-operand-is-known (lane 0))
          (:instance s14-real-operand-typed-nonendpoint-request-enables-every-lookup-lane (lane 0) (n 8))
          s14-real-exp-response-valid-is-the-preceding-qualified-request
          s14-real-31-bit-exponential-response-equals-the-authentic-table-word)
    :in-theory (union-theories '(bitp (:e natp) (:e <) (:e binary-+)
               (:e equal) (:e bitp) posp)
         (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
