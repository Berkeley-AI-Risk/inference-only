(in-package "SV")
(include-book "source-normalization-saved-alu"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-fast-values" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd s03-simple-result-contacts-read-the-saved-word-around-the-source-clock
  (b* (((mv next pre post) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (and (equal (s03-measured-paths (s260-pipeline-outputs :simple) pre) (list (s03-saved-simple-alu-word prior)))
         (equal (s03-measured-paths (s260-pipeline-outputs :simple) post) (list (s03-saved-simple-alu-word next)))))
  :hints (("Goal"
           :use ((:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths '(("core" . "simple_value")))))
           :in-theory (union-theories '(s03-saved-simple-alu-word (:e s03-contact-saved-state-check-p)
                                        (:e s260-pipeline-outputs) (:e s03-work-low-equations)
                                        svexlist-eval-of-cons svexlist-eval-nil
                                        car-cons cdr-cons mv-nth (:e zp))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-a-measured-simple-alu-issue-saves-the-reference-value-using-only-the-selected-operands
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (op (nth code *s14-operation-order*)))
    (implies (and (unsigned-byte-p 4 code) (s260-fast-needed-p op a b c d w10 exp)
                  (equal (s03-measured-paths (s260-pipeline-inputs :simple) pre)
                         (list 1 0 code a b c d w10 exp stale)))
      (equal (s03-saved-simple-alu-word next)
             (loghead 64 (s260-fast-reference op a b c d w10 exp)))))
  :hints (("Goal"
           :use (s03-simple-result-contacts-read-the-saved-word-around-the-source-clock
                 s260-all-active-fast-cases
                 (:instance stories260k-fit03-measured-fast-pipeline-contacts-use-the-shared-arithmetic-equations
                            (group :simple) (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s260-fast-from-stale-registers member-equal (:e equal)
                                        car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(local (fgl::def-fgl-thm s03-the-simple-word-remains-defined-when-the-next-clock-does-not-issue
  (implies (unsigned-byte-p 64 old)
    (equal (s260-pipeline-values :simple (list 0 mul code a b c d w10 exp old)) (list old)))
  :rule-classes nil))

(defthm stories260k-fit03-the-no-issue-clock-preserves-the-measured-simple-alu-word
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (old (s03-saved-simple-alu-word prior)))
    (implies (and (unsigned-byte-p 64 old)
                  (equal (s03-measured-paths (s260-pipeline-inputs :simple) pre)
                         (list 0 mul code a b c d w10 exp old)))
      (equal (s03-saved-simple-alu-word next) old)))
  :hints (("Goal"
           :use (s03-simple-result-contacts-read-the-saved-word-around-the-source-clock
                 (:instance s03-the-simple-word-remains-defined-when-the-next-clock-does-not-issue
                            (old (s03-saved-simple-alu-word prior)))
                 (:instance stories260k-fit03-measured-fast-pipeline-contacts-use-the-shared-arithmetic-equations
                            (group :simple) (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(member-equal (:e equal) car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(local (fgl::def-fgl-thm s03-the-simple-result-mux-selects-the-held-register-for-each-fast-opcode
  (implies (and (unsigned-byte-p 4 code) (unsigned-byte-p 64 word)
                (member-equal code '(0 1 2 3 4 8 10 12 13)))
    (equal (s260-pipeline-values :result (list code mac quotient root word)) (list word)))
  :rule-classes nil))

(defthm stories260k-fit03-the-measured-pre-head-simple-result-selects-the-saved-alu-word
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (word (s03-saved-simple-alu-word prior)))
    (implies (and (unsigned-byte-p 4 code) (unsigned-byte-p 64 word)
                  (member-equal code '(0 1 2 3 4 8 10 12 13))
                  (equal (s03-measured-paths (s260-pipeline-inputs :result) pre)
                         (list code mac quotient root word)))
      (equal (s03-measured-paths (s260-pipeline-outputs :result) pre) (list word))))
  :hints (("Goal"
           :use ((:instance s03-the-simple-result-mux-selects-the-held-register-for-each-fast-opcode
                            (word (s03-saved-simple-alu-word prior)))
                 (:instance stories260k-fit03-measured-fast-pipeline-contacts-use-the-shared-arithmetic-equations
                            (group :result) (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(member-equal (:e equal)) (theory 'minimal-theory))))
  :rule-classes nil)
