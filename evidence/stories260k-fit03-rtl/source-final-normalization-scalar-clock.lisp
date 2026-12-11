(in-package "SV")
(include-book "source-final-normalization-scalar-flow"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-three-normalization-fetch-controls-name-the-physical-gates
  (equal (s03-measured-paths *s03-normalization-scalar-fetch-outputs* pre)
         (list (s03-head-contact "ss_fetch" pre)
               (s03-head-contact "den_fetch" pre)
               (s03-head-contact "a_fetch" pre)))
  :hints (("Goal" :in-theory (e/d (s03-head-contact s03-measured-paths) (svex-env-lookup))))))

(local (defthmd s03-a-defined-normalization-scalar-word-is-unchanged-at-its-unsigned-bus-width
  (implies (unsigned-byte-p width word)
    (equal (4vec-concat width word 0) word))
  :hints (("Goal"
           :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val
                              bitops::loghead-identity)))))

(defthm stories260k-fit03-final-normalization-clocks-capture-the-selected-defined-scalar-at-entry-and-hold-it-through-issue
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (values (s03-normalization-scalars (equal age 0) prior))
       (latched (s03-normalization-scalars nil next)))
    (implies (and (member-equal pc '(91 92 93 95 96 97)) (unsigned-byte-p 7 age)
                  (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre) (list pc age 1)))
      (and (implies (and (member-equal pc '(91 92)) (unsigned-byte-p 48 (nth 0 values)))
                    (equal (nth 0 latched) (nth 0 values)))
           (implies (and (member-equal pc '(93 96)) (unsigned-byte-p 48 (nth 1 values)))
                    (equal (nth 1 latched) (nth 1 values)))
           (implies (and (member-equal pc '(95 96 97)) (unsigned-byte-p 64 (nth 2 values)))
                    (equal (nth 2 latched) (nth 2 values))))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-final-normalization-clocks-fetch-only-the-reference-scalar-operands-at-slot-entry
                            (env (s03-source-edge-environment prior pins common)) (live 1))
                 stories260k-fit03-the-final-normalization-operand-latches-follow-the-measured-fetch-gates
                 (:instance s03-the-three-normalization-fetch-controls-name-the-physical-gates
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :cases ((equal age 0))
           :in-theory (union-theories '(s03-a-defined-normalization-scalar-word-is-unchanged-at-its-unsigned-bus-width
                                        member-equal nth car-cons cdr-cons cons-equal
                                        (:e equal) (:e <) (:e unsigned-byte-p) (:e bitp) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)

(local (defthmd s03-the-final-normalization-operand-latches-project-to-their-measured-contacts
  (let ((words (s03-measured-paths (s03-scalar-contacts nil) pre)))
    (equal (list (nth 1 words) (nth 2 words) (nth 3 words))
           (list (s03-head-contact "ss_operand" pre)
                 (s03-head-contact "den_operand" pre)
                 (s03-head-contact "a_operand" pre))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-head-contact s03-measured-paths (:e s03-scalar-contacts)
                                        (:e svar) car-cons cdr-cons nth (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-final-normalization-measured-operands-are-the-actual-saved-latches
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (equal (list (s03-head-contact "ss_operand" pre)
                 (s03-head-contact "den_operand" pre)
                 (s03-head-contact "a_operand" pre))
           (s03-normalization-scalars nil prior)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-nine-scalar-registers-and-operand-latches-update-from-actual-source-ports
                            (storep nil))
                 (:instance s03-the-final-normalization-operand-latches-project-to-their-measured-contacts
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (union-theories '(s03-normalization-scalars (:e booleanp))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
