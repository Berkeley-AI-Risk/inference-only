(in-package "SV")
(include-book "source-pre-head-intake-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defconst *s03-exponential-no-issue-contacts* '(("issue" . 0) ("op" . 2))))

(local (defthmd s03-the-nonissuing-exponential-operation-disables-both-extracted-fault-checks
  (equal (s260-specialize-expressions *s03-head-fault-equations* *s03-exponential-no-issue-contacts*)
         '(0 0))
  :hints (("Goal"
           :in-theory (union-theories '((:e s260-specialize-expressions) (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-exponential-nonissue-fault-cut-receives-the-measured-issue-and-opcode
  (let ((values (pairlis$ *s03-head-fault-dependencies*
                          (s03-measured-paths *s03-head-fault-input-paths* pre))))
    (implies (and (equal (s03-head-contact "issue" pre) 0)
                  (equal (s03-head-contact "op" pre) 2))
      (s260-binding-agrees-p *s03-exponential-no-issue-contacts* values)))
  :hints (("Goal"
           :in-theory (enable s260-binding-agrees-p s03-measured-paths s03-head-contact
                              svex-env-lookup svex-env-fix)))))

(defthmd s03-the-measured-exponential-operation-cannot-raise-a-core-fault-without-an-issue
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (equal (s03-head-contact "issue" pre) 0)
                  (equal (s03-head-contact "op" pre) 2))
      (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))))
  :hints (("Goal"
           :use (s03-observed-core-fault-checks-use-the-measured-inputs
                 s03-the-nonissuing-exponential-operation-disables-both-extracted-fault-checks
                 (:instance s03-the-exponential-nonissue-fault-cut-receives-the-measured-issue-and-opcode
                            (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s260-specialized-expressions-denote
                            (xs *s03-head-fault-equations*)
                            (bindings *s03-exponential-no-issue-contacts*)
                            (env (pairlis$ *s03-head-fault-dependencies*
                                          (s03-measured-paths *s03-head-fault-input-paths*
                                                             (mv-nth 1 (s03-work-edge env)))))))
           :in-theory (union-theories '(svexlist-eval-of-cons svexlist-eval-nil svex-eval-of-quoted
                                        (:e svex-kind) (:e svex-quote->val))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
