(in-package "SV")
(include-book "source-layer-normalization-divide-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-divide-quotient"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-data-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-idle-engine"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-proper-layer-division-clock-keeps-the-denominator-and-the-activation-probe
  (b* ((entry (list 1 0 pc age lane 0 0 ell pos limit))
       (end (list 1 0 pc (1+ age) lane 0 0 ell pos limit))
       (next (mv-nth 0 (s03-configured-source-edge prior pin common)))
       (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))
       (cold (s14-div-cold iter neg zero divisor shift q remn value fault))
       (den (nth 1 (s03-normalization-scalars t prior))))
    (implies (and (< age 127) (member-equal pc '(8 65)) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (s14-div-idle-inputsp iter neg zero divisor shift q remn value fault x d)
                  (signed-byte-p 48 d) (posp d) (unsigned-byte-p 64 x)
                  (s03-final-divider-scalar-inputs-match-p age prior x d)
                  (equal (s03-iterative-engine-saved :divider prior) (s14-div-slot-state age x d cold))
                  (unsigned-byte-p 6 lane) (unsigned-byte-p 6 probe) (unsigned-byte-p 48 den))
      (and (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (s03-final-divider-scalar-inputs-match-p (1+ age) next x d)
           (equal (s03-iterative-engine-saved :divider next) (s14-div-slot-state (1+ age) x d cold))
           (equal (nth 1 (s03-normalization-scalars t next)) den)
           (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior)))))
  :hints (("Goal"
           :use ((:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins pin))
                 (:instance stories260k-fit03-a-released-layer-rms-divider-edge-advances-the-reference-engine-and-the-actual-cursor
                            (pins pin))
                 stories260k-fit03-the-released-layer-gain-division-and-saturation-clocks-preserve-the-saved-denominator-and-activation-bank)
           :in-theory (union-theories '(acl2::commutativity-of-+ member-equal (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defun s03-follow-the-layer-division-with-carrying-clocks (pins prior common age)
  (if (endp pins) (list prior age)
    (b* (((mv next & &) (s03-configured-source-edge prior (car pins) common)))
      (s03-follow-the-layer-division-with-carrying-clocks (cdr pins) next common (1+ age))))))

(local (defthmd s03-a-positive-layer-division-window-increases-age-before-its-terminal-edge
  (implies (and (natp age) (consp pins) (<= (+ age (len pins)) 127))
    (and (< age 127) (natp (1+ age)) (<= (+ (1+ age) (len (cdr pins))) 127)))
  :hints (("Goal" :in-theory (enable len)))))

(local (defthmd s03-the-released-layer-division-prefix-carries-the-activation-and-denominator
  (b* ((next (s03-service-state-after-pins pins prior common))
       (entry (list 1 0 pc age lane 0 0 ell pos limit))
       (cold (s14-div-cold iter neg zero divisor shift q remn value fault))
       (den (nth 1 (s03-normalization-scalars t prior))))
    (implies (and (member-equal pc '(8 65)) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (natp age) (<= (+ age (len pins)) 127)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s14-div-idle-inputsp iter neg zero divisor shift q remn value fault x d)
                  (signed-byte-p 48 d) (posp d) (unsigned-byte-p 64 x)
                  (s03-final-divider-scalar-inputs-match-p age prior x d)
                  (equal (s03-iterative-engine-saved :divider prior) (s14-div-slot-state age x d cold))
                  (unsigned-byte-p 6 lane) (unsigned-byte-p 6 probe) (unsigned-byte-p 48 den))
      (and (equal (nth 1 (s03-normalization-scalars t next)) den)
           (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior)))))
  :hints (("Goal" :induct (s03-follow-the-layer-division-with-carrying-clocks pins prior common age)
           :in-theory (union-theories '(s03-service-state-after-pins s03-released-uncancelled-core-pin-prefix-p
                                        (:induction s03-follow-the-layer-division-with-carrying-clocks)
                                        len endp natp acl2::fix acl2::unicity-of-0 acl2::commutativity-of-+
                                        (:e <) (:e binary-+) (:type-prescription len))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-a-positive-layer-division-window-increases-age-before-its-terminal-edge
                 (:instance s03-a-proper-layer-division-clock-keeps-the-denominator-and-the-activation-probe
                            (pin (car pins))))))))

(local (defthmd s03-the-completed-layer-division-digits-fit-the-saved-registers
  (implies (and (unsigned-byte-p 64 d) (posp d))
    (s14-div-wordsp (s14-div-digits 64 (s14-div-magnitude x) d)))
  :hints (("Goal" :use ((:instance s14-div-invariant-at-every-digit (i 64) (m (s14-div-magnitude x))))
           :in-theory (e/d (s14-div-wordsp s14-div-invariant s14-div-shift s14-div-magnitude)
                           (s14-div-digits s14-div-correct-p s14-div-prefix loghead unsigned-byte-p logext))))))

(local (defthmd s03-the-layer-divider-engine-is-typed-idle-after-consuming-a-nonzero-division
  (implies (and (signed-byte-p 48 d) (posp d) (unsigned-byte-p 64 x))
    (s03-typed-idle-engine-p :divider (s14-div-slot-state 128 x d cold)))
  :hints (("Goal"
           :use s03-the-completed-layer-division-digits-fit-the-saved-registers
           :in-theory (union-theories '(s03-typed-idle-engine-p s14-div-slot-state s14-div-answer s14-div-cold
                                        s14-div-idle-inputsp s14-div-wordsp nth cons-equal car-cons cdr-cons
                                        signed-byte-p unsigned-byte-p integer-range-p posp
                                        (:e equal) (:e eql) (:e <) (:e expt) (:e bitp) (:e binary-+) (:e zp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-128-released-layer-rms-divider-clocks-retire-the-exact-quotient-and-preserve-the-defined-layer-data
  (b* ((entry (list 1 0 pc 0 lane 0 0 ell pos limit))
       (end (list 1 0 (+ pc 1) 0 lane 0 0 ell pos limit))
       (next (s03-service-state-after-pins pins prior common))
       (cold (s14-div-cold iter neg zero divisor shift q remn value fault))
       (den (nth 1 (s03-normalization-scalars t prior)))
       (quotient (acl2::tp-value :div (list (list :immediate (logext 64 x)) (list :immediate d)))))
    (implies (and (member-equal pc '(8 65)) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 128)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s14-div-idle-inputsp iter neg zero divisor shift q remn value fault x d)
                  (signed-byte-p 48 d) (posp d) (unsigned-byte-p 64 x)
                  (s03-final-divider-scalar-inputs-match-p 0 prior x d)
                  (equal (s03-iterative-engine-saved :divider prior) cold)
                  (unsigned-byte-p 6 lane) (unsigned-byte-p 6 probe) (unsigned-byte-p 48 den))
      (and (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (equal (nth 2 (s03-normalization-scalars t next)) (loghead 64 quotient))
           (equal (nth 1 (s03-normalization-scalars t next)) den)
           (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior))
           (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider next)))))
  :hints (("Goal"
           :use ((:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length (count 127))
                 (:instance s03-a-single-uncancelled-source-pin-retires-at-the-measured-clock
                            (prior (s03-service-state-after-pins (take 127 pins) prior common)) (pins (nthcdr 127 pins)))
                 (:instance stories260k-fit03-each-released-prefix-of-a-layer-rms-divider-slot-reaches-the-mathematical-state-before-retirement
                            (pins (take 127 pins)) (age 0))
                 (:instance s03-the-released-layer-division-prefix-carries-the-activation-and-denominator
                            (pins (take 127 pins)) (age 0))
                 (:instance stories260k-fit03-a-released-layer-rms-divider-edge-advances-the-reference-engine-and-the-actual-cursor
                            (prior (s03-service-state-after-pins (take 127 pins) prior common))
                            (pins (car (nthcdr 127 pins))) (age 127))
                 (:instance stories260k-fit03-the-retiring-layer-rms-divider-writes-the-reference-quotient-without-changing-the-denominator
                            (prior (s03-service-state-after-pins (take 127 pins) prior common)) (pins (car (nthcdr 127 pins))))
                 (:instance stories260k-fit03-the-released-layer-gain-division-and-saturation-clocks-preserve-the-saved-denominator-and-activation-bank
                            (prior (s03-service-state-after-pins (take 127 pins) prior common))
                            (pin (car (nthcdr 127 pins))) (age 127))
                 (:instance s03-the-layer-divider-engine-is-typed-idle-after-consuming-a-nonzero-division
                            (cold (s14-div-cold iter neg zero divisor shift q remn value fault))))
           :expand ((s14-div-slot-state 0 x d (s14-div-cold iter neg zero divisor shift q remn value fault)))
           :in-theory (set-difference-theories
                        (union-theories '(acl2::commutativity-of-+ member-equal (:e equal) (:e <) (:e natp) (:e binary-+) (:e unary--))
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))
  :rule-classes nil)
