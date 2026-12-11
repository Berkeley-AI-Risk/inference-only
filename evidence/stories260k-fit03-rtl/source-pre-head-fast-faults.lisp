(in-package "SV")
(include-book "source-head-no-fault"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-active-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "source-pre-head-cursor-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defun s03-the-unselected-engine-gates-are-constant-zero-p (op)
  (or (member-equal op '(2 9 11))
      (equal (s260-specialize-expressions *s03-head-fault-equations* (list (cons "op" op))) '(0 0)))))

(local (defun s03-check-unselected-engine-gates (count)
  (if (zp count) t
    (and (s03-the-unselected-engine-gates-are-constant-zero-p (1- count))
         (s03-check-unselected-engine-gates (1- count))))))

(local (defthmd s03-every-pre-head-opcode-that-selects-no-engine-has-constant-zero-fault-gates
  (s03-check-unselected-engine-gates 16)
  :hints (("Goal" :in-theory (union-theories '((:e s03-check-unselected-engine-gates))
                                             (theory 'minimal-theory))))))

(local (defthmd s03-the-unselected-engine-gate-check-covers-each-opcode-in-its-prefix
  (implies (and (natp op) (< op (nfix count)) (s03-check-unselected-engine-gates count))
    (s03-the-unselected-engine-gates-are-constant-zero-p op))
  :hints (("Goal" :induct (s03-check-unselected-engine-gates count)
           :in-theory (e/d (s03-check-unselected-engine-gates)
                           (s03-the-unselected-engine-gates-are-constant-zero-p
                            (s03-the-unselected-engine-gates-are-constant-zero-p)))))))

(local (defthmd s03-the-measured-opcode-is-the-lookup-in-the-fault-input-environment
  (equal (svex-env-lookup "op"
            (pairlis$ *s03-head-fault-dependencies* (s03-measured-paths *s03-head-fault-input-paths* pre)))
         (s03-head-contact "op" pre))
  :hints (("Goal" :in-theory (enable s03-measured-paths s03-head-contact svex-env-lookup svex-env-fix)))))

(local (defthmd s03-an-existing-opcode-word-is-a-consistent-source-environment-binding
  (let ((op (svex-env-lookup "op" env)))
    (implies (integerp op) (s260-binding-agrees-p (list (cons "op" op)) env)))
  :hints (("Goal" :in-theory (enable s260-binding-agrees-p)))))

(local (defthmd s03-a-defined-pre-head-operation-with-no-engine-selection-has-zero-fault-outputs
  (let ((op (svex-env-lookup "op" env)))
    (implies (and (unsigned-byte-p 4 op) (not (member-equal op '(2 9 11))))
      (equal (svexlist-eval *s03-head-fault-equations* env) '(0 0))))
  :hints (("Goal"
           :use (s03-every-pre-head-opcode-that-selects-no-engine-has-constant-zero-fault-gates
                 (:instance s03-the-unselected-engine-gate-check-covers-each-opcode-in-its-prefix
                            (count 16) (op (svex-env-lookup "op" env)))
                 s03-an-existing-opcode-word-is-a-consistent-source-environment-binding
                 (:instance s260-specialized-expressions-denote
                            (xs *s03-head-fault-equations*) (bindings (list (cons "op" (svex-env-lookup "op" env))))))
           :in-theory (union-theories '(s03-the-unselected-engine-gates-are-constant-zero-p unsigned-byte-p
                                        integer-range-p natp (:e expt) (:e <) (:e equal) (:e nfix)
                                        svexlist-eval-of-cons svexlist-eval-nil svex-eval-of-quoted
                                        (:e svex-kind) (:e svex-quote->val) cons-equal car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-a-fast-opcode-other-than-the-exponential-lut-cannot-raise-an-engine-fault
  (let* ((pre (mv-nth 1 (s03-work-edge env)))
         (op (s03-head-contact "op" pre)))
    (implies (and (unsigned-byte-p 4 op) (not (member-equal op '(2 9 11))))
      (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))))
  :hints (("Goal"
           :use (s03-observed-core-fault-checks-use-the-measured-inputs
                 (:instance s03-the-measured-opcode-is-the-lookup-in-the-fault-input-environment
                            (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-a-defined-pre-head-operation-with-no-engine-selection-has-zero-fault-outputs
                            (env (pairlis$ *s03-head-fault-dependencies*
                                           (s03-measured-paths *s03-head-fault-input-paths* (mv-nth 1 (s03-work-edge env)))))))
           :in-theory (set-difference-theories (theory 'minimal-theory) '(mv-nth))
           :do-not-induct t))
  :rule-classes nil)
