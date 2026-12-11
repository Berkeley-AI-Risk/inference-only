(in-package "SV")
(include-book "source-final-normalization-execution-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-schedule"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-normalization-selected-faults"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-scalar-enables"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-reset-port"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-eight-final-normalization-sites-have-defined-selected-opcodes
  (implies (member-equal pc '(90 91 92 93 94 95 96 97))
    (and (unsigned-byte-p 8 pc) (<= 90 pc) (< pc 98)
         (member-equal (s03-final-normalization-opcode pc) '(0 5 6 9 10 11))))
  :hints (("Goal" :in-theory (enable member-equal (:e s03-final-normalization-opcode))))))

(local (defthmd s03-a-normalization-intake-edge-with-no-issue-or-retirement-has-no-selected-fault
  (b* ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (member-equal (s03-head-contact "op" pre) '(0 5 6 9 10 11))
                  (equal (s03-head-contact "issue" pre) 0)
                  (equal (s03-head-contact "store" pre) 0))
      (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))))
  :hints (("Goal"
           :use stories260k-fit03-normalization-fault-checks-need-only-the-active-selected-engine-contacts
           :in-theory (union-theories '((:e bitp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-first-two-normalization-ages-do-not-yet-retire
  (implies (member-equal age '(0 1))
    (and (not (equal age 2)) (not (equal age 7)) (not (equal age 127))
         (equal (s03-final-normalization-cursor-successor pc age lane pos)
                (list 1 0 pc (1+ age) lane 0 0 0 pos pos))))
  :hints (("Goal"
           :in-theory (enable member-equal s03-final-normalization-cursor-successor)))))

(defthm stories260k-fit03-a-released-final-normalization-intake-clock-drives-the-physical-fetch-coordinates-and-advances-only-age
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (cursor (list 1 0 pc age lane 0 0 0 pos pos))
       (following (list 1 0 pc (1+ age) lane 0 0 0 pos pos)))
    (implies (and (member-equal age '(0 1)) (member-equal pc '(90 91 92 93 94 95 96 97))
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pins) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre)
                  (list pc age lane 0 1 0))
           (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre) (list pc age 1))
           (equal (s03-pre-head-saved-cursor next) following)
           (s14-progress-domain following))))
  :hints (("Goal"
           :use (s03-the-eight-final-normalization-sites-have-defined-selected-opcodes
                 s03-the-first-two-normalization-ages-do-not-yet-retire
                 stories260k-fit03-the-core-reset-contact-reads-the-actual-binary-service-pin
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age lane 0 0 0 pos pos)))
                 stories260k-fit03-the-released-final-normalization-instructions-have-the-exact-issue-and-retirement-contacts
                 stories260k-fit03-the-released-final-normalization-memory-ports-follow-the-saved-cursor
                 (:instance s03-a-normalization-intake-edge-with-no-issue-or-retirement-has-no-selected-fault
                            (env (s03-source-edge-environment prior pins common)))
                 stories260k-fit03-released-final-normalization-advances-the-actual-lane-and-slot-age-with-quiet-fault-checks)
           :in-theory (union-theories '(nth len true-listp car-cons cdr-cons (:e bitp)
                                        (:e equal) (:e <) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
