(in-package "SV")
(include-book "source-final-normalization-slow-slots"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-idle-engine"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-final-division-digits-fit-the-physical-divider-registers
  (implies (and (unsigned-byte-p 64 d) (posp d))
    (s14-div-wordsp (s14-div-digits 64 (s14-div-magnitude x) d)))
  :hints (("Goal" :use ((:instance s14-div-invariant-at-every-digit (i 64) (m (s14-div-magnitude x))))
           :in-theory (e/d (s14-div-wordsp s14-div-invariant s14-div-shift s14-div-magnitude)
                           (s14-div-digits s14-div-correct-p s14-div-prefix loghead unsigned-byte-p logext))))))

(local (defthmd s03-a-consumed-divider-answer-is-in-the-typed-idle-state
  (implies (and (unsigned-byte-p 64 d) (posp d))
    (s03-typed-idle-engine-p :divider (s14-div-slot-state 128 x d cold)))
  :hints (("Goal"
           :use s03-the-final-division-digits-fit-the-physical-divider-registers
           :in-theory (union-theories '(s03-typed-idle-engine-p s14-div-slot-state s14-div-answer s14-div-cold
                                        s14-div-idle-inputsp s14-div-wordsp nth cons-equal car-cons cdr-cons
                                        (:e equal) (:e eql) (:e <) (:e unsigned-byte-p) (:e bitp)
                                        (:e integerp) (:e binary-+) (:e zp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthm s03-a-typed-idle-divider-can-accept-the-new-physical-operands
  (implies (and (s03-typed-idle-engine-p :divider regs) (unsigned-byte-p 64 x)
                (signed-byte-p 48 d) (posp d))
    (and (equal regs (s14-div-cold (nth 1 regs) (nth 2 regs) (nth 3 regs) (nth 4 regs) (nth 5 regs)
                                  (nth 6 regs) (nth 7 regs) (nth 9 regs) (nth 10 regs)))
         (s14-div-idle-inputsp (nth 1 regs) (nth 2 regs) (nth 3 regs) (nth 4 regs) (nth 5 regs)
                              (nth 6 regs) (nth 7 regs) (nth 9 regs) (nth 10 regs) x d)
         (unsigned-byte-p 64 d)))
  :hints (("Goal" :in-theory (e/d (s03-typed-idle-engine-p s14-div-idle-inputsp
                                   signed-byte-p unsigned-byte-p integer-range-p posp)
                                  (s14-div-cold s14-div-wordsp nth))))
  :rule-classes nil))

(defthm stories260k-fit03-the-complete-released-normalization-divide-clocks-retire-the-exact-quotient-and-restore-typed-idle
  (b* ((entry (list 1 0 96 0 lane 0 0 0 pos pos))
       (end (list 1 0 97 0 lane 0 0 0 pos pos))
       (next (s03-service-state-after-pins pins prior common))
       (regs (s03-iterative-engine-saved :divider prior))
       (result (acl2::tp-value :div (list (list :immediate (logext 64 x)) (list :immediate d)))))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 128)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s03-typed-idle-engine-p :divider regs)
                  (unsigned-byte-p 64 x) (signed-byte-p 48 d) (posp d)
                  (s03-final-divider-scalar-inputs-match-p 0 prior x d))
      (and (equal (nth 2 (s03-normalization-scalars t next)) (loghead 64 result))
           (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider next)))))
  :hints (("Goal"
           :use ((:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length (count 127))
                 (:instance s03-a-single-uncancelled-source-pin-retires-at-the-measured-clock
                            (prior (s03-service-state-after-pins (take 127 pins) prior common))
                            (pins (nthcdr 127 pins)))
                 (:instance s03-a-typed-idle-divider-can-accept-the-new-physical-operands
                            (regs (s03-iterative-engine-saved :divider prior)))
                 (:instance stories260k-fit03-128-released-divider-clocks-retire-the-reference-quotient-and-enter-saturation
                            (iter (nth 1 (s03-iterative-engine-saved :divider prior)))
                            (neg (nth 2 (s03-iterative-engine-saved :divider prior)))
                            (zero (nth 3 (s03-iterative-engine-saved :divider prior)))
                            (divisor (nth 4 (s03-iterative-engine-saved :divider prior)))
                            (shift (nth 5 (s03-iterative-engine-saved :divider prior)))
                            (q (nth 6 (s03-iterative-engine-saved :divider prior)))
                            (remn (nth 7 (s03-iterative-engine-saved :divider prior)))
                            (value (nth 9 (s03-iterative-engine-saved :divider prior)))
                            (fault (nth 10 (s03-iterative-engine-saved :divider prior))))
                 (:instance stories260k-fit03-a-released-uncancelled-final-divider-prefix-reaches-its-physical-age-and-mathematical-state
                            (age 0) (pins (take 127 pins))
                            (iter (nth 1 (s03-iterative-engine-saved :divider prior)))
                            (neg (nth 2 (s03-iterative-engine-saved :divider prior)))
                            (zero (nth 3 (s03-iterative-engine-saved :divider prior)))
                            (divisor (nth 4 (s03-iterative-engine-saved :divider prior)))
                            (shift (nth 5 (s03-iterative-engine-saved :divider prior)))
                            (q (nth 6 (s03-iterative-engine-saved :divider prior)))
                            (remn (nth 7 (s03-iterative-engine-saved :divider prior)))
                            (value (nth 9 (s03-iterative-engine-saved :divider prior)))
                            (fault (nth 10 (s03-iterative-engine-saved :divider prior))))
                 (:instance stories260k-fit03-a-released-final-divider-edge-preserves-its-operands-and-advances-the-engine-and-physical-cursor
                            (age 127) (pins (car (nthcdr 127 pins)))
                            (prior (s03-service-state-after-pins (take 127 pins) prior common))
                            (iter (nth 1 (s03-iterative-engine-saved :divider prior)))
                            (neg (nth 2 (s03-iterative-engine-saved :divider prior)))
                            (zero (nth 3 (s03-iterative-engine-saved :divider prior)))
                            (divisor (nth 4 (s03-iterative-engine-saved :divider prior)))
                            (shift (nth 5 (s03-iterative-engine-saved :divider prior)))
                            (q (nth 6 (s03-iterative-engine-saved :divider prior)))
                            (remn (nth 7 (s03-iterative-engine-saved :divider prior)))
                            (value (nth 9 (s03-iterative-engine-saved :divider prior)))
                            (fault (nth 10 (s03-iterative-engine-saved :divider prior))))
                 (:instance s03-a-consumed-divider-answer-is-in-the-typed-idle-state
                            (cold (s14-div-cold (nth 1 (s03-iterative-engine-saved :divider prior))
                                                (nth 2 (s03-iterative-engine-saved :divider prior))
                                                (nth 3 (s03-iterative-engine-saved :divider prior))
                                                (nth 4 (s03-iterative-engine-saved :divider prior))
                                                (nth 5 (s03-iterative-engine-saved :divider prior))
                                                (nth 6 (s03-iterative-engine-saved :divider prior))
                                                (nth 7 (s03-iterative-engine-saved :divider prior))
                                                (nth 9 (s03-iterative-engine-saved :divider prior))
                                                (nth 10 (s03-iterative-engine-saved :divider prior))))))
           :expand ((s14-div-slot-state 0 x d
                       (s14-div-cold (nth 1 (s03-iterative-engine-saved :divider prior))
                                     (nth 2 (s03-iterative-engine-saved :divider prior))
                                     (nth 3 (s03-iterative-engine-saved :divider prior))
                                     (nth 4 (s03-iterative-engine-saved :divider prior))
                                     (nth 5 (s03-iterative-engine-saved :divider prior))
                                     (nth 6 (s03-iterative-engine-saved :divider prior))
                                     (nth 7 (s03-iterative-engine-saved :divider prior))
                                     (nth 9 (s03-iterative-engine-saved :divider prior))
                                     (nth 10 (s03-iterative-engine-saved :divider prior)))))
           :in-theory (set-difference-theories
                        (union-theories '((:e natp) (:e <) (:e equal) (:e binary-+) (:e unary--))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not-induct t))
  :rule-classes nil)
