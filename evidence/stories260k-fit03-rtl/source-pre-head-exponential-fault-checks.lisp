(in-package "SV")
(include-book "source-pre-head-intake-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defconst *s03-healthy-exponential-fault-contacts*
  '(("op" . 2) ("exp_fault" . 0) ("exp_range" . 0) ("exp_valid" . 1))))

(local (defthmd s03-the-good-exponential-response-disables-both-extracted-fault-checks
  (equal (s260-specialize-expressions *s03-head-fault-equations* *s03-healthy-exponential-fault-contacts*)
         '(0 0))
  :hints (("Goal"
           :in-theory (union-theories '((:e s260-specialize-expressions) (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-exponential-fault-cut-receives-the-selected-opcode-and-response-contacts
  (let ((values (pairlis$ *s03-head-fault-dependencies*
                          (s03-measured-paths *s03-head-fault-input-paths* pre))))
    (implies (and (equal (s03-head-contact "op" pre) 2)
                  (equal (s03-head-contact "exp_fault" pre) 0)
                  (equal (s03-head-contact "exp_range" pre) 0)
                  (equal (s03-head-contact "exp_valid" pre) 1))
      (s260-binding-agrees-p *s03-healthy-exponential-fault-contacts* values)))
  :hints (("Goal"
           :in-theory (enable s260-binding-agrees-p s03-measured-paths s03-head-contact
                              svex-env-lookup svex-env-fix)))))

(defthmd s03-the-measured-exponential-issue-with-a-good-response-cannot-raise-a-core-fault
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (equal (s03-head-contact "op" pre) 2)
                  (equal (s03-head-contact "exp_fault" pre) 0)
                  (equal (s03-head-contact "exp_range" pre) 0)
                  (equal (s03-head-contact "exp_valid" pre) 1))
      (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))))
  :hints (("Goal"
           :use (s03-observed-core-fault-checks-use-the-measured-inputs
                 s03-the-good-exponential-response-disables-both-extracted-fault-checks
                 (:instance s03-the-exponential-fault-cut-receives-the-selected-opcode-and-response-contacts
                            (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s260-specialized-expressions-denote
                            (xs *s03-head-fault-equations*)
                            (bindings *s03-healthy-exponential-fault-contacts*)
                            (env (pairlis$ *s03-head-fault-dependencies*
                                          (s03-measured-paths *s03-head-fault-input-paths*
                                                             (mv-nth 1 (s03-work-edge env)))))))
           :in-theory (union-theories '(svexlist-eval-of-cons svexlist-eval-nil svex-eval-of-quoted
                                        (:e svex-kind) (:e svex-quote->val))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
