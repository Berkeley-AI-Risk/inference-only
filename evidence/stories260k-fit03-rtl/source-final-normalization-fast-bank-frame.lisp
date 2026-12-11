(in-package "SV")
(include-book "source-final-normalization-bank-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-activation-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-uncancelled-core-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-each-released-gain-scale-or-saturation-clock-frames-the-denominator-and-unwritten-lanes
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (cursor (list 1 0 pc age lane 0 0 0 pos pos))
       (end (s03-final-normalization-cursor-successor pc age lane pos))
       (den (nth 1 (s03-normalization-scalars t prior))))
    (implies (and (member-equal pc '(94 95 97)) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (unsigned-byte-p 6 probe) (unsigned-byte-p 48 den))
      (and (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior))
           (implies (not (and (equal pc 97) (equal age 7) (equal probe lane)))
             (equal (s03-physical-final-normalization-word probe next)
                    (s03-physical-final-normalization-word probe prior)))
           (equal (nth 1 (s03-normalization-scalars t next)) den)
           (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-core-reset-contact-reads-the-actual-binary-service-pin (pins pin))
                 (:instance stories260k-fit03-each-released-fast-final-normalization-clock-advances-the-source-cursor-without-a-fault
                            (pins pin))
                 (:instance stories260k-fit03-every-released-final-normalization-clock-frames-each-physical-activation-word
                            (pins pin))
                 (:instance stories260k-fit03-a-released-final-normalization-edge-preserves-unwritten-normalized-lanes-and-the-available-denominator
                            (pins pin)))
           :in-theory (set-difference-theories
                        (union-theories '(member-equal nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal) (:e bitp))
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))))

(local (defun s03-follow-a-released-numerical-normalization-slot (pins prior common age)
  (if (endp pins) (list prior age)
    (b* (((mv next & &) (s03-configured-source-edge prior (car pins) common)))
      (s03-follow-a-released-numerical-normalization-slot (cdr pins) next common (1+ age))))))

(local (defthm s03-a-fast-normalization-clock-prefix-has-room-for-one-more-clock-before-retirement
  (implies (and (consp pins) (natp age) (<= (+ age (len pins)) 7))
    (and (< age 7) (natp (1+ age)) (<= (+ (1+ age) (len (cdr pins))) 7)))
  :hints (("Goal" :in-theory (enable len)))
  :rule-classes nil))

(local (defthmd s03-all-gain-scale-and-saturation-clocks-through-age-seven-frame-both-banks-and-the-denominator
  (b* ((entry (list 1 0 pc age lane 0 0 0 pos pos))
       (next (s03-service-state-after-pins pins prior common))
       (den (nth 1 (s03-normalization-scalars t prior))))
    (implies (and (member-equal pc '(94 95 97)) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (natp age) (<= (+ age (len pins)) 7)
                  (unsigned-byte-p 6 probe) (unsigned-byte-p 48 den)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common))
      (and (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior))
           (equal (s03-physical-final-normalization-word probe next)
                  (s03-physical-final-normalization-word probe prior))
           (equal (nth 1 (s03-normalization-scalars t next)) den))))
  :hints (("Goal" :induct (s03-follow-a-released-numerical-normalization-slot pins prior common age)
           :in-theory (union-theories '(endp (:induction s03-follow-a-released-numerical-normalization-slot))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor
                 s03-a-fast-normalization-clock-prefix-has-room-for-one-more-clock-before-retirement
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins (car pins)))
                 (:instance s03-each-released-gain-scale-or-saturation-clock-frames-the-denominator-and-unwritten-lanes
                            (pin (car pins))))
           :in-theory (union-theories '(s03-final-normalization-cursor-successor member-equal endp (:e equal))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :expand ((s03-service-state-after-pins pins prior common))
           :in-theory (union-theories '(endp) (theory 'minimal-theory))))))

(defthm stories260k-fit03-complete-released-gain-scale-and-saturation-slots-preserve-the-denominator-and-unwritten-banks
  (b* ((entry (list 1 0 pc 0 lane 0 0 0 pos pos))
       (next (s03-service-state-after-pins pins prior common))
       (den (nth 1 (s03-normalization-scalars t prior))))
    (implies (and (member-equal pc '(94 95 97)) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 8)
                  (unsigned-byte-p 6 probe) (unsigned-byte-p 48 den)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common))
      (and (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior))
           (implies (not (and (equal pc 97) (equal probe lane)))
             (equal (s03-physical-final-normalization-word probe next)
                    (s03-physical-final-normalization-word probe prior)))
           (equal (nth 1 (s03-normalization-scalars t next)) den))))
  :hints (("Goal"
           :use ((:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length (count 7))
                 (:instance s03-a-single-uncancelled-source-pin-retires-at-the-measured-clock
                            (pins (nthcdr 7 pins)) (prior (s03-service-state-after-pins (take 7 pins) prior common)))
                 (:instance s03-all-gain-scale-and-saturation-clocks-through-age-seven-frame-both-banks-and-the-denominator
                            (age 0) (pins (take 7 pins)))
                 (:instance stories260k-fit03-a-released-fast-final-normalization-prefix-frames-the-actual-activation-bank-through-age-seven
                            (age 0) (pins (take 7 pins)))
                 (:instance s03-each-released-gain-scale-or-saturation-clock-frames-the-denominator-and-unwritten-lanes
                            (age 7) (pin (car (nthcdr 7 pins)))
                            (prior (s03-service-state-after-pins (take 7 pins) prior common))))
           :in-theory (union-theories '(member-equal (:e equal) (:e natp) (:e <) (:e binary-+) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
