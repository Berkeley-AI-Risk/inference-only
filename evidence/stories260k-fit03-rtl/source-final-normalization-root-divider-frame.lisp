(in-package "SV")
(include-book "source-final-normalization-root-control-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-idle-engine"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-uncancelled-core-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-released-physical-root-clock-frames-the-idle-divider
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (entry (list 1 0 93 age lane 0 0 0 pos pos))
       (regs (s03-iterative-engine-saved :divider prior)))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (s03-typed-idle-engine-p :divider regs))
      (equal (s03-iterative-engine-saved :divider next) regs)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-core-reset-contact-reads-the-actual-binary-service-pin (pins pin))
                 (:instance s03-the-released-final-root-pre-edge-decodes-the-exact-input-gates (pins pin))
                 (:instance stories260k-fit03-a-released-unselected-iterative-engine-continues-to-hold-its-typed-idle-registers
                            (engine :divider) (pins pin)))
           :in-theory (set-difference-theories
                        (union-theories '(member-equal s03-iterative-opcode (:e bitp) (:e equal) (:e unsigned-byte-p))
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))))

(local (defun s03-follow-root-clocks-without-using-the-divider (pins prior common age)
  (if (endp pins) (list prior age)
    (b* (((mv next & &) (s03-configured-source-edge prior (car pins) common)))
      (s03-follow-root-clocks-without-using-the-divider (cdr pins) next common (1+ age))))))

(local (defthmd s03-a-proper-root-prefix-clock-leaves-time-before-consume
  (implies (and (consp pins) (natp age) (<= (+ age (len pins)) 127))
    (and (< age 127) (natp (1+ age)) (<= (+ (1+ age) (len (cdr pins))) 127)))
  :hints (("Goal" :in-theory (enable len)))))

(local (defthmd s03-a-released-root-prefix-through-age-127-frames-the-idle-divider
  (b* ((cursor (list 1 0 93 age lane 0 0 0 pos pos))
       (next (s03-service-state-after-pins pins prior common))
       (cold (s14-root-cold iter shift remn root value fault))
       (regs (s03-iterative-engine-saved :divider prior)))
    (implies (and (natp age) (<= (+ age (len pins)) 127) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s14-root-idle-inputsp iter shift remn root value fault radicand)
                  (s03-final-root-scalar-input-matches-p age prior radicand)
                  (equal (s03-iterative-engine-saved :root prior) (s14-root-slot-state age radicand cold))
                  (s03-typed-idle-engine-p :divider regs))
      (equal (s03-iterative-engine-saved :divider next) regs)))
  :hints (("Goal" :induct (s03-follow-root-clocks-without-using-the-divider pins prior common age)
           :in-theory (union-theories '(s03-service-state-after-pins s03-released-uncancelled-core-pin-prefix-p
                                        (:induction s03-follow-root-clocks-without-using-the-divider)
                                        len endp natp acl2::fix acl2::unicity-of-0 acl2::commutativity-of-+
                                        (:e <) (:e binary-+) (:type-prescription len))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-a-proper-root-prefix-clock-leaves-time-before-consume
                 s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor
                 (:instance s03-a-released-physical-root-clock-frames-the-idle-divider (pin (car pins)))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins (car pins)))
                 (:instance stories260k-fit03-a-released-final-root-edge-preserves-the-radicand-and-advances-the-engine-and-physical-cursor
                            (pins (car pins))))
           :in-theory (union-theories '(s03-final-normalization-cursor-successor
                                        s03-service-state-after-pins
                                        member-equal len endp natp acl2::fix acl2::commutativity-of-+
                                        (:e <) (:e equal) (:e binary-+) (:type-prescription len))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-all-128-released-final-root-clocks-preserve-the-idle-divider
  (b* ((entry (list 1 0 93 0 lane 0 0 0 pos pos))
       (next (s03-service-state-after-pins pins prior common))
       (cold (s14-root-cold iter shift remn root value fault))
       (regs (s03-iterative-engine-saved :divider prior)))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 128)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s14-root-idle-inputsp iter shift remn root value fault radicand)
                  (s03-final-root-scalar-input-matches-p 0 prior radicand)
                  (equal (s03-iterative-engine-saved :root prior) cold)
                  (s03-typed-idle-engine-p :divider regs))
      (equal (s03-iterative-engine-saved :divider next) regs)))
  :hints (("Goal"
           :use ((:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length (count 127))
                 (:instance s03-a-single-uncancelled-source-pin-retires-at-the-measured-clock
                            (prior (s03-service-state-after-pins (take 127 pins) prior common)) (pins (nthcdr 127 pins)))
                 (:instance s03-a-released-root-prefix-through-age-127-frames-the-idle-divider
                            (age 0) (pins (take 127 pins)))
                 (:instance stories260k-fit03-a-released-uncancelled-final-root-prefix-reaches-its-physical-age-and-mathematical-state
                            (age 0) (probe 0) (pins (take 127 pins)))
                 (:instance s03-a-released-physical-root-clock-frames-the-idle-divider
                            (age 127) (pin (car (nthcdr 127 pins)))
                            (prior (s03-service-state-after-pins (take 127 pins) prior common))))
           :in-theory (union-theories '(s14-root-slot-state (:e unsigned-byte-p) (:e natp) (:e <)
                                        (:e equal) (:e binary-+) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
