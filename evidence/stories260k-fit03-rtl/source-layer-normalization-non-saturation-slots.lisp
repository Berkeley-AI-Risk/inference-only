(in-package "SV")
(include-book "source-layer-normalization-non-saturation-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-output-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-divide-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthm stories260k-fit03-an-eight-clock-layer-gain-or-scale-slot-frames-denominator-and-normalized-words
  (b* ((entry (list 1 0 pc 0 lane 0 0 ell pos limit))
       (next (s03-service-state-after-pins pins prior common))
       (den (nth 1 (s03-normalization-scalars t prior))))
    (implies (and (member-equal pc '(6 7 63 64))
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (not (member-equal (car (s14-progress-decode pc pos)) '(2 9 11)))
                  (unsigned-byte-p 6 lane) (unsigned-byte-p 6 probe) (unsigned-byte-p 48 den)
                  (true-listp pins) (equal (len pins) 8)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common))
      (and (equal (nth 1 (s03-normalization-scalars t next)) den)
           (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior))
           (equal (s03-physical-final-normalization-word probe next)
                  (s03-physical-final-normalization-word probe prior)))))
  :hints (("Goal"
           :use ((:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length (count 7))
                 (:instance stories260k-fit03-a-released-fast-layer-rms-prefix-frames-denominator-activation-and-normalized-words
                            (age 0) (pins (take 7 pins)))
                 (:instance stories260k-fit03-a-released-fast-prefix-preserves-the-instruction-before-retirement-and-holds-after-issue
                            (age 0) (i lane) (j 0) (k 0) (pins (take 7 pins)))
                 (:instance s03-a-single-uncancelled-source-pin-retires-at-the-measured-clock
                            (pins (nthcdr 7 pins)) (prior (s03-service-state-after-pins (take 7 pins) prior common)))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (pins (car (nthcdr 7 pins))) (prior (s03-service-state-after-pins (take 7 pins) prior common)))
                 (:instance stories260k-fit03-the-released-layer-gain-division-and-saturation-clocks-preserve-the-saved-denominator-and-activation-bank
                            (pin (car (nthcdr 7 pins))) (age 7)
                            (prior (s03-service-state-after-pins (take 7 pins) prior common)))
                 (:instance stories260k-fit03-a-released-layer-gain-scale-or-divide-clock-preserves-the-normalized-bank
                            (pin (car (nthcdr 7 pins))) (age 7)
                            (prior (s03-service-state-after-pins (take 7 pins) prior common))))
           :in-theory (union-theories '(member-equal (:e natp) (:e equal) (:e <) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)

(local (defun s03-follow-the-nonretiring-layer-divider-carry (pins prior common age)
  (if (endp pins) (list prior age)
    (b* (((mv next & &) (s03-configured-source-edge prior (car pins) common)))
      (s03-follow-the-nonretiring-layer-divider-carry (cdr pins) next common (1+ age))))))

(local (defthmd s03-a-proper-layer-divider-prefix-can-take-its-first-clock
  (implies (and (consp pins) (natp age) (<= (+ age (len pins)) 127))
    (and (< age 127) (natp (1+ age)) (<= (+ (1+ age) (len (cdr pins))) 127)))
  :hints (("Goal" :in-theory (enable len)))))

(local (defthmd s03-a-released-layer-divider-prefix-frames-the-selected-normalized-word
  (b* ((entry (list 1 0 pc age lane 0 0 ell pos limit))
       (next (s03-service-state-after-pins pins prior common))
       (cold (s14-div-cold iter neg zero divisor shift q remn value fault)))
    (implies (and (member-equal pc '(8 65))
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (natp age) (<= (+ age (len pins)) 127)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s14-div-idle-inputsp iter neg zero divisor shift q remn value fault x d)
                  (signed-byte-p 48 d) (posp d) (unsigned-byte-p 64 x)
                  (s03-final-divider-scalar-inputs-match-p age prior x d)
                  (equal (s03-iterative-engine-saved :divider prior) (s14-div-slot-state age x d cold))
                  (unsigned-byte-p 6 lane) (unsigned-byte-p 6 probe))
      (equal (s03-physical-final-normalization-word probe next)
             (s03-physical-final-normalization-word probe prior))))
  :hints (("Goal"
           :induct (s03-follow-the-nonretiring-layer-divider-carry pins prior common age)
           :in-theory (union-theories '(endp (:induction s03-follow-the-nonretiring-layer-divider-carry))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-a-proper-layer-divider-prefix-can-take-its-first-clock
                 s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins (car pins)))
                 (:instance stories260k-fit03-a-released-layer-rms-divider-edge-advances-the-reference-engine-and-the-actual-cursor
                            (pins (car pins)))
                 (:instance stories260k-fit03-a-released-layer-gain-scale-or-divide-clock-preserves-the-normalized-bank
                            (pin (car pins))))
           :expand ((s03-service-state-after-pins pins prior common))
           :in-theory (union-theories '(endp member-equal acl2::commutativity-of-+ (:e <) (:e equal))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :expand ((s03-service-state-after-pins pins prior common))
           :in-theory (union-theories '(endp) (theory 'minimal-theory))))))

(defthm stories260k-fit03-all-128-layer-divider-clocks-preserve-every-normalized-word
  (b* ((entry (list 1 0 pc 0 lane 0 0 ell pos limit))
       (next (s03-service-state-after-pins pins prior common))
       (cold (s14-div-cold iter neg zero divisor shift q remn value fault)))
    (implies (and (member-equal pc '(8 65))
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 128)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s14-div-idle-inputsp iter neg zero divisor shift q remn value fault x d)
                  (signed-byte-p 48 d) (posp d) (unsigned-byte-p 64 x)
                  (s03-final-divider-scalar-inputs-match-p 0 prior x d)
                  (equal (s03-iterative-engine-saved :divider prior) cold)
                  (unsigned-byte-p 6 lane) (unsigned-byte-p 6 probe))
      (equal (s03-physical-final-normalization-word probe next)
             (s03-physical-final-normalization-word probe prior))))
  :hints (("Goal"
           :use ((:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length (count 127))
                 (:instance s03-a-released-layer-divider-prefix-frames-the-selected-normalized-word
                            (age 0) (pins (take 127 pins)))
                 (:instance stories260k-fit03-each-released-prefix-of-a-layer-rms-divider-slot-reaches-the-mathematical-state-before-retirement
                            (age 0) (pins (take 127 pins)))
                 (:instance s03-a-single-uncancelled-source-pin-retires-at-the-measured-clock
                            (pins (nthcdr 127 pins)) (prior (s03-service-state-after-pins (take 127 pins) prior common)))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (pins (car (nthcdr 127 pins))) (prior (s03-service-state-after-pins (take 127 pins) prior common)))
                 (:instance stories260k-fit03-a-released-layer-gain-scale-or-divide-clock-preserves-the-normalized-bank
                            (pin (car (nthcdr 127 pins))) (age 127)
                            (prior (s03-service-state-after-pins (take 127 pins) prior common))))
           :expand ((s14-div-slot-state 0 x d (s14-div-cold iter neg zero divisor shift q remn value fault)))
           :in-theory (union-theories '(member-equal (:e natp) (:e equal) (:e <) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
