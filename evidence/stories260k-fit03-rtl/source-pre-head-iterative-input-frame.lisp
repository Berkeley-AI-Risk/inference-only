(in-package "SV")
(include-book "source-pre-head-iterative-schedule"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-iterative-slot-input-words (engine regs req x d consume)
  (append (if (equal engine :root)
              (list 1 0 req x consume)
            (list 1 0 req x d consume))
          regs))

(defund s03-iterative-slot-input-env (engine regs req x d consume)
  (pairlis$ (s260-arithmetic-input-names engine)
            (s03-iterative-slot-input-words engine regs req x d consume)))

(local (defconst *s03-iterative-request-disabled* '(("request_valid_i" . 0))))

(local (defund s03-retained-iterative-contacts (engine)
  (append '("rst_n" "cancel_i" "request_valid_i" "response_ready_i")
          (s260-arithmetic-output-names engine))))

(local (defthmd s03-the-no-request-source-equations-remove-both-operand-contacts
  (implies (member-eq engine '(:root :divider))
    (subsetp-equal (svexlist-vars (s260-specialize-expressions (s260-arithmetic-eqs engine)
                                                             *s03-iterative-request-disabled*))
                   (svarlist-fix (s03-retained-iterative-contacts engine))))
  :hints (("Goal" :cases ((equal engine :root))
           :in-theory (union-theories '(member-equal (:e equal) (:e s260-specialize-expressions)
                                        (:e s260-arithmetic-eqs) (:e svexlist-vars)
                                        (:e s03-retained-iterative-contacts) (:e svarlist-fix) (:e subsetp-equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-off-request-operand-changes-preserve-the-checked-contact-environment
  (let ((old (s03-iterative-slot-input-env engine regs 0 old-x old-d consume))
        (new (s03-iterative-slot-input-env engine regs 0 x d consume)))
    (implies (member-eq engine '(:root :divider))
      (and (s260-binding-agrees-p *s03-iterative-request-disabled* old)
           (s260-binding-agrees-p *s03-iterative-request-disabled* new)
           (equal (svex-env-extract (s03-retained-iterative-contacts engine) old)
                  (svex-env-extract (s03-retained-iterative-contacts engine) new)))))
  :hints (("Goal" :cases ((equal engine :root))
           :in-theory (enable s03-retained-iterative-contacts s03-iterative-slot-input-env
                              s03-iterative-slot-input-words
                              s260-arithmetic-input-names s260-arithmetic-output-names
                              s260-binding-agrees-p svex-env-extract svex-env-fastlookup svex-env-lookup)))))

(defthm stories260k-fit03-the-iterative-slot-transition-ignores-either-operand-outside-the-request-clock
  (let ((eqs (s260-arithmetic-eqs engine)))
    (implies (member-eq engine '(:root :divider))
      (equal (svexlist-eval eqs (s03-iterative-slot-input-env engine regs 0 old-x old-d consume))
             (svexlist-eval eqs (s03-iterative-slot-input-env engine regs 0 x d consume)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s03-the-no-request-source-equations-remove-both-operand-contacts
                 s03-off-request-operand-changes-preserve-the-checked-contact-environment
                 (:instance s260-specialized-expressions-denote (xs (s260-arithmetic-eqs engine))
                            (bindings *s03-iterative-request-disabled*)
                            (env (s03-iterative-slot-input-env engine regs 0 old-x old-d consume)))
                 (:instance s260-specialized-expressions-denote (xs (s260-arithmetic-eqs engine))
                            (bindings *s03-iterative-request-disabled*)
                            (env (s03-iterative-slot-input-env engine regs 0 x d consume)))
                 (:instance svexlist-eval-extract-var-superset
                            (x (s260-specialize-expressions (s260-arithmetic-eqs engine) *s03-iterative-request-disabled*))
                            (vars (s03-retained-iterative-contacts engine))
                            (env (s03-iterative-slot-input-env engine regs 0 old-x old-d consume)))
                 (:instance svexlist-eval-extract-var-superset
                            (x (s260-specialize-expressions (s260-arithmetic-eqs engine) *s03-iterative-request-disabled*))
                            (vars (s03-retained-iterative-contacts engine))
                            (env (s03-iterative-slot-input-env engine regs 0 x d consume))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
