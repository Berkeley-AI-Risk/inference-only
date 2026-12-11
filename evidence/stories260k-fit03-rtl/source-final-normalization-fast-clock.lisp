(in-package "SV")
(include-book "source-final-normalization-schedule"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-execution-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-normalization-selected-faults"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-six-fast-final-normalization-sites-cannot-select-an-iterative-fault
  (implies (member-equal pc '(90 91 92 94 95 97))
    (let ((op (s03-final-normalization-opcode pc)))
      (and (member-equal op '(0 5 6 9 10 11))
           (not (equal op 9)) (not (equal op 11)))))
  :hints (("Goal" :in-theory (enable member-equal (:e s03-final-normalization-opcode))))))

(defthm stories260k-fit03-each-released-fast-final-normalization-clock-advances-the-source-cursor-without-a-fault
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (cursor (s03-pre-head-saved-cursor prior))
       (pc (nth 2 cursor))
       (age (nth 3 cursor))
       (lane (nth 4 cursor))
       (pos (nth 8 cursor))
       (expected (s03-final-normalization-cursor-successor pc age lane pos)))
    (implies (and (s14-progress-domain cursor) (member-equal pc '(90 91 92 94 95 97))
                  (equal (s03-head-contact "rst_n" pre) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))
           (equal (s03-head-contact "issue" pre) (if (equal age 2) 1 0))
           (equal (s03-head-contact "store" pre) (if (equal age 7) 1 0))
           (equal (s03-pre-head-saved-cursor next) expected)
           (s14-progress-domain expected))))
  :hints (("Goal"
           :use ((:instance s03-the-six-fast-final-normalization-sites-cannot-select-an-iterative-fault
                            (pc (nth 2 (s03-pre-head-saved-cursor prior))))
                 (:instance s03-a-reached-final-normalization-cursor-is-a-six-bit-lane-with-one-fixed-tape-position
                            (saved prior))
                 s03-the-saved-working-cursor-projects-to-the-existing-launch-and-fault-words
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (s03-pre-head-saved-cursor prior)))
                 (:instance stories260k-fit03-the-released-final-normalization-instructions-have-the-exact-issue-and-retirement-contacts
                            (pc (nth 2 (s03-pre-head-saved-cursor prior))) (age (nth 3 (s03-pre-head-saved-cursor prior)))
                            (lane (nth 4 (s03-pre-head-saved-cursor prior))) (pos (nth 8 (s03-pre-head-saved-cursor prior))))
                 (:instance stories260k-fit03-normalization-fault-checks-need-only-the-active-selected-engine-contacts
                            (env (s03-source-edge-environment prior pins common)))
                 stories260k-fit03-released-final-normalization-advances-the-actual-lane-and-slot-age-with-quiet-fault-checks)
           :in-theory (union-theories '(member-equal (:e equal) (:e <) (:e bitp))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
