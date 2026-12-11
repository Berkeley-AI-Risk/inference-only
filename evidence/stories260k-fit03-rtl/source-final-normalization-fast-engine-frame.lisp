(in-package "SV")
(include-book "source-final-normalization-activation-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-idle-engine"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-uncancelled-core-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-none-of-the-fast-normalization-operations-select-either-iterative-engine
  (implies (and (member-equal pc '(90 91 92 94 95 97)) (member-eq engine '(:root :divider)))
    (and (unsigned-byte-p 8 pc) (<= 90 pc) (< pc 98)
         (unsigned-byte-p 4 (s03-final-normalization-opcode pc))
         (not (equal (s03-final-normalization-opcode pc) (s03-iterative-opcode engine)))))
  :hints (("Goal" :in-theory (union-theories '(member-equal (:e s03-final-normalization-opcode)
                                               (:e s03-iterative-opcode) (:e unsigned-byte-p) (:e equal) (:e <))
                                             (theory 'minimal-theory))))))

(local (defthmd s03-a-fast-normalization-clock-frames-the-idle-engine-and-follows-the-decoded-cursor
  (b* ((entry (list 1 0 pc age lane 0 0 0 pos pos))
       (end (s03-final-normalization-cursor-successor pc age lane pos))
       (regs (s03-iterative-engine-saved engine prior))
       ((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common))))
    (implies (and (member-equal pc '(90 91 92 94 95 97)) (member-eq engine '(:root :divider))
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (s03-typed-idle-engine-p engine regs)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (s03-iterative-engine-saved engine next) regs)
           (equal (s03-pre-head-saved-cursor next) end)
           (s14-progress-domain end))))
  :hints (("Goal"
           :use (s03-none-of-the-fast-normalization-operations-select-either-iterative-engine
                 (:instance stories260k-fit03-the-core-reset-contact-reads-the-actual-binary-service-pin (pins pin))
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age lane 0 0 0 pos pos)))
                 (:instance stories260k-fit03-the-released-final-normalization-instructions-have-the-exact-issue-and-retirement-contacts
                            (pins pin))
                 (:instance stories260k-fit03-each-released-fast-final-normalization-clock-advances-the-source-cursor-without-a-fault
                            (pins pin))
                 (:instance stories260k-fit03-a-released-unselected-iterative-engine-continues-to-hold-its-typed-idle-registers
                            (pins pin)))
           :in-theory (set-difference-theories
                        (union-theories '(len true-listp nth car-cons cdr-cons
                                          (:e equal) (:e <) (:e zp) (:e bitp) (:e binary-+))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not-induct t))))

(local (defun s03-follow-idle-engine-through-fast-normalization-ages (pins prior common age)
  (if (endp pins) (list prior age)
    (b* (((mv next & &) (s03-configured-source-edge prior (car pins) common)))
      (s03-follow-idle-engine-through-fast-normalization-ages (cdr pins) next common (1+ age))))))

(local (defthmd s03-a-nonempty-fast-idle-engine-prefix-advances-one-age-toward-retirement
  (implies (and (consp pins) (natp age) (<= (+ age (len pins)) 7))
    (and (< age 7) (natp (1+ age)) (<= (+ (1+ age) (len (cdr pins))) 7)))
  :hints (("Goal" :in-theory (enable len)))))

(defthmd s03-an-idle-engine-retains-all-words-through-the-fast-prefix-up-to-retirement
  (b* ((entry (list 1 0 pc age lane 0 0 0 pos pos))
       (regs (s03-iterative-engine-saved engine prior))
       (next (s03-service-state-after-pins pins prior common)))
    (implies (and (member-equal pc '(90 91 92 94 95 97)) (member-eq engine '(:root :divider))
                  (natp age) (<= (+ age (len pins)) 7)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s03-typed-idle-engine-p engine regs))
      (equal (s03-iterative-engine-saved engine next) regs)))
  :hints (("Goal" :induct (s03-follow-idle-engine-through-fast-normalization-ages pins prior common age)
           :in-theory (union-theories '(endp (:induction s03-follow-idle-engine-through-fast-normalization-ages))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor
                 s03-a-nonempty-fast-idle-engine-prefix-advances-one-age-toward-retirement
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins (car pins)))
                 (:instance s03-a-fast-normalization-clock-frames-the-idle-engine-and-follows-the-decoded-cursor
                            (pin (car pins))))
           :in-theory (union-theories '(s03-final-normalization-cursor-successor endp member-equal)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :expand ((s03-service-state-after-pins pins prior common))
           :in-theory (union-theories '(endp) (theory 'minimal-theory)))))

(defthm stories260k-fit03-eight-released-fast-normalization-clocks-advance-the-cursor-and-frame-either-idle-iterative-engine
  (b* ((entry (list 1 0 pc 0 lane 0 0 0 pos pos))
       (expected (s03-final-normalization-cursor-successor pc 7 lane pos))
       (next (s03-service-state-after-pins pins prior common))
       (regs (s03-iterative-engine-saved engine prior)))
    (implies (and (member-equal pc '(90 91 92 94 95 97)) (member-eq engine '(:root :divider))
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 8)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s03-typed-idle-engine-p engine regs))
      (and (equal (s03-iterative-engine-saved engine next) regs)
           (equal (s03-pre-head-saved-cursor next) expected)
           (s14-progress-domain expected))))
  :hints (("Goal"
           :use ((:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length (count 7))
                 (:instance s03-a-single-uncancelled-source-pin-retires-at-the-measured-clock
                            (prior (s03-service-state-after-pins (take 7 pins) prior common)) (pins (nthcdr 7 pins)))
                 (:instance s03-an-idle-engine-retains-all-words-through-the-fast-prefix-up-to-retirement
                            (pins (take 7 pins)) (age 0))
                 (:instance stories260k-fit03-a-released-fast-final-normalization-prefix-frames-the-actual-activation-bank-through-age-seven
                            (pins (take 7 pins)) (age 0) (probe 0))
                 (:instance s03-a-fast-normalization-clock-frames-the-idle-engine-and-follows-the-decoded-cursor
                            (prior (s03-service-state-after-pins (take 7 pins) prior common))
                            (age 7) (pin (car (nthcdr 7 pins)))))
           :in-theory (union-theories '((:e unsigned-byte-p) (:e natp) (:e <) (:e equal) (:e binary-+) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
