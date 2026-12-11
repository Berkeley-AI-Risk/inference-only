(in-package "SV")
(include-book "source-sampled-exponential-live-invariant"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parked-core-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defconst *s03-parked-exponential-request-terms*
  (list (car (s03-exponential-pre-equations *s03-physical-exp-input-paths*)))))

(local (defthmd s03-the-actual-exponential-request-specializes-to-zero-with-the-core-parked
  (equal (s260-specialize-expressions *s03-parked-exponential-request-terms* *s03-parked-issue-busy-bindings*)
         '(0))
  :hints (("Goal"
           :in-theory (union-theories '((:e s260-specialize-expressions) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd s03-the-selected-exponential-request-expression-denotes-the-measured-child-request
  (equal (svexlist-eval *s03-parked-exponential-request-terms* env)
         (list (car (s03-physical-exp-input-values env))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-physical-exp-input-values (:e s03-exponential-pre-equations)
                                        svexlist-eval-of-cons svexlist-eval-nil car-cons)
                                      (theory 'minimal-theory))))))

(defthmd s03-a-released-parked-core-physically-disables-the-exponential-request
  (implies (and (equal (car pins) 1) (s03-physical-core-engines-are-parked-p prior))
    (equal (car (s03-physical-exp-input-values (s03-source-edge-environment prior pins common))) 0))
  :hints (("Goal"
           :use (s03-a-released-source-clock-supplies-the-parked-work-bindings-from-its-saved-busy-words
                 s03-the-actual-exponential-request-specializes-to-zero-with-the-core-parked
                 (:instance s03-the-selected-exponential-request-expression-denotes-the-measured-child-request
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s260-specialized-expressions-denote (xs *s03-parked-exponential-request-terms*)
                            (bindings *s03-parked-issue-busy-bindings*)
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(svexlist-eval-of-cons svexlist-eval-nil svex-eval-of-quoted
                                        cons-equal (:e svex-kind) (:e svex-quote->val))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd stories260k-fit03-the-parked-core-keeps-the-saved-exponential-response-invariant-on-released-service-clocks
  (b* ((common (s260-source-configuration))
       (env (s03-source-edge-environment prior pin common))
       ((mv & pre &) (s03-work-edge env)))
    (implies (and (equal (car pin) 1) (s03-physical-core-engines-are-parked-p prior)
                  (bitp (s03-head-contact "cancel" pre))
                  (s03-saved-exponential-response-is-safe-p prior))
      (s03-saved-exponential-response-is-safe-p (mv-nth 0 (s03-trained-work-edge prior pin)))))
  :hints (("Goal"
           :use ((:instance s03-a-released-parked-core-physically-disables-the-exponential-request
                            (pins pin) (common (s260-source-configuration)))
                 stories260k-fit03-a-released-exponential-clock-preserves-the-saved-response-invariant)
           :in-theory (union-theories '(bitp) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
