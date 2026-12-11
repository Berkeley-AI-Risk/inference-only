(in-package "SV")
(include-book "source-final-normalization-divider-control-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-bank-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-uncancelled-core-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-an-uncancelled-division-clock-frames-the-activation-and-normalized-banks-and-denominator
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (cursor (list 1 0 96 age lane 0 0 0 pos pos))
       (den (nth 1 (s03-normalization-scalars t prior))))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (unsigned-byte-p 6 probe) (unsigned-byte-p 48 den))
      (and (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior))
           (equal (s03-physical-final-normalization-word probe next)
                  (s03-physical-final-normalization-word probe prior))
           (equal (nth 1 (s03-normalization-scalars t next)) den))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-every-released-final-normalization-clock-frames-each-physical-activation-word
                            (pc 96) (pins pin))
                 (:instance stories260k-fit03-a-released-final-normalization-edge-preserves-unwritten-normalized-lanes-and-the-available-denominator
                            (pc 96) (pins pin)))
           :in-theory (union-theories '((:e equal) (:e member-equal)) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-division-clock-before-age-127-advances-the-run-while-preserving-the-two-banks
  (b* ((cursor (list 1 0 96 age lane 0 0 0 pos pos))
       (next-cursor (list 1 0 96 (1+ age) lane 0 0 0 pos pos))
       (next (mv-nth 0 (s03-configured-source-edge prior pin common)))
       (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))
       (cold (s14-div-cold iter neg zero divisor shift q remn value fault))
       (den (nth 1 (s03-normalization-scalars t prior))))
    (implies (and (< age 127) (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (s14-div-idle-inputsp iter neg zero divisor shift q remn value fault x d)
                  (signed-byte-p 48 d) (posp d) (unsigned-byte-p 6 probe) (unsigned-byte-p 48 den)
                  (s03-final-divider-scalar-inputs-match-p age prior x d)
                  (equal (s03-iterative-engine-saved :divider prior) (s14-div-slot-state age x d cold)))
      (and (equal (s03-pre-head-saved-cursor next) next-cursor) (s14-progress-domain next-cursor)
           (s03-final-divider-scalar-inputs-match-p (1+ age) next x d)
           (equal (s03-iterative-engine-saved :divider next) (s14-div-slot-state (1+ age) x d cold))
           (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior))
           (equal (s03-physical-final-normalization-word probe next)
                  (s03-physical-final-normalization-word probe prior))
           (equal (nth 1 (s03-normalization-scalars t next)) den))))
  :hints (("Goal"
           :use (s03-an-uncancelled-division-clock-frames-the-activation-and-normalized-banks-and-denominator
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins pin))
                 (:instance stories260k-fit03-a-released-final-divider-edge-preserves-its-operands-and-advances-the-engine-and-physical-cursor
                            (pins pin)))
           :in-theory (union-theories '(s03-final-normalization-cursor-successor (:e member-equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defun s03-follow-the-division-clocks-with-banks-framed (pins prior common age)
  (if (endp pins) (list prior age)
    (b* (((mv next & &) (s03-configured-source-edge prior (car pins) common)))
      (s03-follow-the-division-clocks-with-banks-framed (cdr pins) next common (1+ age))))))

(local (defthm s03-each-clock-on-a-proper-division-prefix-precedes-terminal-retirement
  (implies (and (consp pins) (natp age) (<= (+ age (len pins)) 127))
    (and (< age 127) (natp (1+ age)) (<= (+ (1+ age) (len (cdr pins))) 127)
         (equal (+ (1+ age) (len (cdr pins))) (+ age (len pins)))))
  :hints (("Goal" :in-theory (enable len)))
  :rule-classes nil))

(local (defthm s03-a-released-division-prefix-keeps-both-banks-and-the-denominator-through-age-127
  (b* ((cursor (list 1 0 96 age lane 0 0 0 pos pos))
       (next (s03-service-state-after-pins pins prior common))
       (end-age (+ age (len pins)))
       (cold (s14-div-cold iter neg zero divisor shift q remn value fault))
       (den (nth 1 (s03-normalization-scalars t prior))))
    (implies (and (natp age) (<= end-age 127) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s14-div-idle-inputsp iter neg zero divisor shift q remn value fault x d)
                  (signed-byte-p 48 d) (posp d) (unsigned-byte-p 6 probe) (unsigned-byte-p 48 den)
                  (s03-final-divider-scalar-inputs-match-p age prior x d)
                  (equal (s03-iterative-engine-saved :divider prior) (s14-div-slot-state age x d cold)))
      (and (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior))
           (equal (s03-physical-final-normalization-word probe next)
                  (s03-physical-final-normalization-word probe prior))
           (equal (nth 1 (s03-normalization-scalars t next)) den))))
  :hints (("Goal" :induct (s03-follow-the-division-clocks-with-banks-framed pins prior common age)
           :in-theory (union-theories '(s03-service-state-after-pins s03-released-uncancelled-core-pin-prefix-p
                                        (:induction s03-follow-the-division-clocks-with-banks-framed)
                                        len endp natp acl2::fix acl2::unicity-of-0 acl2::commutativity-of-+
                                        (:e <) (:e binary-+) (:type-prescription len))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-each-clock-on-a-proper-division-prefix-precedes-terminal-retirement
                 (:instance s03-a-division-clock-before-age-127-advances-the-run-while-preserving-the-two-banks
                            (pin (car pins))))))
  :rule-classes nil))

(defthm stories260k-fit03-128-released-divider-clocks-preserve-the-physical-activation-bank-normalized-bank-and-denominator
  (b* ((entry (list 1 0 96 0 lane 0 0 0 pos pos))
       (next (s03-service-state-after-pins pins prior common))
       (cold (s14-div-cold iter neg zero divisor shift q remn value fault))
       (den (nth 1 (s03-normalization-scalars t prior))))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 128)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s14-div-idle-inputsp iter neg zero divisor shift q remn value fault x d)
                  (signed-byte-p 48 d) (posp d) (unsigned-byte-p 6 probe) (unsigned-byte-p 48 den)
                  (s03-final-divider-scalar-inputs-match-p 0 prior x d)
                  (equal (s03-iterative-engine-saved :divider prior) cold))
      (and (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior))
           (equal (s03-physical-final-normalization-word probe next)
                  (s03-physical-final-normalization-word probe prior))
           (equal (nth 1 (s03-normalization-scalars t next)) den))))
  :hints (("Goal"
           :use ((:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length (count 127))
                 (:instance s03-a-single-uncancelled-source-pin-retires-at-the-measured-clock
                            (prior (s03-service-state-after-pins (take 127 pins) prior common)) (pins (nthcdr 127 pins)))
                 (:instance s03-a-released-division-prefix-keeps-both-banks-and-the-denominator-through-age-127
                            (age 0) (pins (take 127 pins)))
                 (:instance stories260k-fit03-a-released-uncancelled-final-divider-prefix-reaches-its-physical-age-and-mathematical-state
                            (age 0) (pins (take 127 pins)))
                 (:instance s03-an-uncancelled-division-clock-frames-the-activation-and-normalized-banks-and-denominator
                            (age 127) (pin (car (nthcdr 127 pins)))
                            (prior (s03-service-state-after-pins (take 127 pins) prior common))))
           :in-theory (union-theories '(s14-div-slot-state (:e natp) (:e <) (:e equal) (:e binary-+) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
