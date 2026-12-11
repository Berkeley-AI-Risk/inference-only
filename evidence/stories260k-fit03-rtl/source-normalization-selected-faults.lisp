(in-package "SV")
(include-book "source-head-no-fault"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-active-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

(defund s03-normalization-healthy-fault-bindings (op issue store)
  (list* (cons "op" op) (cons "issue" issue) (cons "store" store)
         (case op
           (9 (append (if (equal issue 1) '(("div_ready" . 1)) nil)
                      (if (equal store 1) '(("div_valid" . 1) ("div_fault" . 0)) nil)))
           (11 (append (if (equal issue 1) '(("root_ready" . 1)) nil)
                       (if (equal store 1) '(("root_valid" . 1) ("root_fault" . 0)) nil)))
           (otherwise nil))))

(local (defund s03-normalization-faults-with-known-active-contacts (op issue store)
  (svexlist-rewrite-top
   (svexlist-compose *s03-head-fault-equations* (s03-normalization-healthy-fault-bindings op issue store)))))

(local (defthmd s03-known-normalization-issue-and-store-contacts-eliminate-all-fault-terms
  (implies (and (member-equal op '(0 5 6 9 10 11)) (bitp issue) (bitp store))
    (equal (s03-normalization-faults-with-known-active-contacts op issue store) '(0 0)))
  :hints (("Goal"
           :cases ((equal op 0) (equal op 5) (equal op 6) (equal op 9) (equal op 10) (equal op 11)
                   (equal issue 0) (equal store 0))
           :in-theory (union-theories '(member-equal bitp (:e equal)
                                        (:e s03-normalization-faults-with-known-active-contacts))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-normalization-fault-specialization-fixes-only-the-measured-environment-values
  (implies (and (member-equal op '(0 5 6 9 10 11)) (bitp issue) (bitp store)
                (equal (svex-env-lookup "op" values) op)
                (equal (svex-env-lookup "issue" values) issue)
                (equal (svex-env-lookup "store" values) store)
                (implies (equal op 9)
                  (and (implies (equal issue 1) (equal (svex-env-lookup "div_ready" values) 1))
                       (implies (equal store 1)
                         (and (equal (svex-env-lookup "div_valid" values) 1)
                              (equal (svex-env-lookup "div_fault" values) 0)))))
                (implies (equal op 11)
                  (and (implies (equal issue 1) (equal (svex-env-lookup "root_ready" values) 1))
                       (implies (equal store 1)
                         (and (equal (svex-env-lookup "root_valid" values) 1)
                              (equal (svex-env-lookup "root_fault" values) 0))))))
    (let ((bindings (s03-normalization-healthy-fault-bindings op issue store)))
      (and (equal (svex-alist-eval bindings values) bindings)
           (svex-envs-agree vars (append bindings values) values))))
  :hints (("Goal"
           :cases ((equal op 9) (equal op 11) (equal issue 0) (equal store 0))
           :in-theory (e/d (s03-normalization-healthy-fault-bindings svex-alist-eval svex-alist-eval-aux svex-eval
                            svex-envs-agree-by-witness svex-env-lookup-of-cons-split bitp)
                           (svex-env-lookup))
           :do-not-induct t))))

(local (defthmd s03-the-core-fault-input-values-are-their-observed-source-contacts
  (let ((values (pairlis$ *s03-head-fault-dependencies* (s03-measured-paths *s03-head-fault-input-paths* pre))))
    (and (equal (svex-env-lookup "op" values) (s03-head-contact "op" pre))
         (equal (svex-env-lookup "issue" values) (s03-head-contact "issue" pre))
         (equal (svex-env-lookup "store" values) (s03-head-contact "store" pre))
         (equal (svex-env-lookup "div_ready" values) (s03-head-contact "div_ready" pre))
         (equal (svex-env-lookup "div_valid" values) (s03-head-contact "div_valid" pre))
         (equal (svex-env-lookup "div_fault" values) (s03-head-contact "div_fault" pre))
         (equal (svex-env-lookup "root_ready" values) (s03-head-contact "root_ready" pre))
         (equal (svex-env-lookup "root_valid" values) (s03-head-contact "root_valid" pre))
         (equal (svex-env-lookup "root_fault" values) (s03-head-contact "root_fault" pre))))
  :hints (("Goal" :in-theory (enable s03-measured-paths s03-head-contact svex-env-lookup svex-env-fix)))))

(local (defthmd s03-specializing-the-normalization-fault-equations-preserves-their-measured-value
  (let* ((bindings (s03-normalization-healthy-fault-bindings op issue store))
         (variables (svexlist-vars *s03-head-fault-equations*)))
    (implies (and (equal (svex-alist-eval bindings values) bindings)
                  (svex-envs-agree variables (append bindings values) values))
      (equal (svexlist-eval (s03-normalization-faults-with-known-active-contacts op issue store) values)
             (svexlist-eval *s03-head-fault-equations* values))))
  :hints (("Goal"
           :use ((:instance svexlist-eval-when-envs-agree
                            (x *s03-head-fault-equations*) (env2 values)
                            (env1 (append (s03-normalization-healthy-fault-bindings op issue store) values))))
           :in-theory (union-theories '(s03-normalization-faults-with-known-active-contacts
                                        svexlist-rewrite-top-correct svexlist-eval-of-svexlist-compose)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-normalization-fault-checks-need-only-the-active-selected-engine-contacts
  (b* ((pre (mv-nth 1 (s03-work-edge env)))
       (op (s03-head-contact "op" pre))
       (issue (s03-head-contact "issue" pre))
       (store (s03-head-contact "store" pre)))
    (implies (and (member-equal op '(0 5 6 9 10 11)) (bitp issue) (bitp store)
                  (implies (equal op 9)
                    (and (implies (equal issue 1) (equal (s03-head-contact "div_ready" pre) 1))
                         (implies (equal store 1)
                           (and (equal (s03-head-contact "div_valid" pre) 1)
                                (equal (s03-head-contact "div_fault" pre) 0)))))
                  (implies (equal op 11)
                    (and (implies (equal issue 1) (equal (s03-head-contact "root_ready" pre) 1))
                         (implies (equal store 1)
                           (and (equal (s03-head-contact "root_valid" pre) 1)
                                (equal (s03-head-contact "root_fault" pre) 0))))))
      (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))))
  :hints (("Goal"
           :use (s03-observed-core-fault-checks-use-the-measured-inputs
                 (:instance s03-the-core-fault-input-values-are-their-observed-source-contacts
                            (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-known-normalization-issue-and-store-contacts-eliminate-all-fault-terms
                            (op (s03-head-contact "op" (mv-nth 1 (s03-work-edge env))))
                            (issue (s03-head-contact "issue" (mv-nth 1 (s03-work-edge env))))
                            (store (s03-head-contact "store" (mv-nth 1 (s03-work-edge env)))))
                 (:instance s03-normalization-fault-specialization-fixes-only-the-measured-environment-values
                            (values (pairlis$ *s03-head-fault-dependencies*
                                              (s03-measured-paths *s03-head-fault-input-paths* (mv-nth 1 (s03-work-edge env)))))
                            (op (s03-head-contact "op" (mv-nth 1 (s03-work-edge env))))
                            (issue (s03-head-contact "issue" (mv-nth 1 (s03-work-edge env))))
                            (store (s03-head-contact "store" (mv-nth 1 (s03-work-edge env))))
                            (vars (svexlist-vars *s03-head-fault-equations*)))
                 (:instance s03-specializing-the-normalization-fault-equations-preserves-their-measured-value
                            (values (pairlis$ *s03-head-fault-dependencies*
                                              (s03-measured-paths *s03-head-fault-input-paths* (mv-nth 1 (s03-work-edge env)))))
                            (op (s03-head-contact "op" (mv-nth 1 (s03-work-edge env))))
                            (issue (s03-head-contact "issue" (mv-nth 1 (s03-work-edge env))))
                            (store (s03-head-contact "store" (mv-nth 1 (s03-work-edge env))))))
           :in-theory (union-theories '(svexlist-eval-of-cons svexlist-eval-nil svex-eval-of-quoted
                                        (:e svex-kind) (:e svex-quote->val))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
