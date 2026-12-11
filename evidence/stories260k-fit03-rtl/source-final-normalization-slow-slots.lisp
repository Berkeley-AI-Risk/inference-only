(in-package "SV")
(include-book "source-final-normalization-root-writeback"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-divider-writeback"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-uncancelled-core-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthm stories260k-fit03-128-released-root-clocks-retire-the-reference-denominator-and-enter-the-gain-loop
  (b* ((next (s03-service-state-after-pins pins prior common))
       (entry (list 1 0 93 0 lane 0 0 0 pos pos))
       (end (list 1 0 94 0 0 0 0 0 pos pos))
       (cold (s14-root-cold iter shift remn root value fault)))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 128) (unsigned-byte-p 6 probe)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s14-root-idle-inputsp iter shift remn root value fault radicand)
                  (s03-final-root-scalar-input-matches-p 0 prior radicand)
                  (equal (s03-iterative-engine-saved :root prior) cold))
      (and (equal (nth 1 (s03-normalization-scalars t next))
                  (acl2::tp-value :isqrt (list (list :immediate radicand))))
           (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior))
           (equal (s03-pre-head-saved-cursor next) end)
           (s14-progress-domain end))))
  :hints (("Goal"
           :use ((:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length (count 127))
                 (:instance s03-a-single-uncancelled-source-pin-retires-at-the-measured-clock
                            (prior (s03-service-state-after-pins (take 127 pins) prior common))
                            (pins (nthcdr 127 pins)))
                 (:instance stories260k-fit03-the-complete-released-final-root-slot-writes-the-integer-root-of-its-physical-saved-radicand
                            (work (take 127 pins)) (retire-pin (car (nthcdr 127 pins)))))
           :in-theory (union-theories '((:e natp) (:e <) (:e equal) (:e binary-+) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)

(defthm stories260k-fit03-128-released-divider-clocks-retire-the-reference-quotient-and-enter-saturation
  (b* ((next (s03-service-state-after-pins pins prior common))
       (entry (list 1 0 96 0 lane 0 0 0 pos pos))
       (end (list 1 0 97 0 lane 0 0 0 pos pos))
       (cold (s14-div-cold iter neg zero divisor shift q remn value fault))
       (result (acl2::tp-value :div (list (list :immediate (logext 64 x)) (list :immediate d)))))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 128)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s14-div-idle-inputsp iter neg zero divisor shift q remn value fault x d)
                  (signed-byte-p 48 d) (posp d)
                  (s03-final-divider-scalar-inputs-match-p 0 prior x d)
                  (equal (s03-iterative-engine-saved :divider prior) cold))
      (and (equal (nth 2 (s03-normalization-scalars t next)) (loghead 64 result))
           (equal (s03-pre-head-saved-cursor next) end)
           (s14-progress-domain end))))
  :hints (("Goal"
           :use ((:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length (count 127))
                 (:instance s03-a-single-uncancelled-source-pin-retires-at-the-measured-clock
                            (prior (s03-service-state-after-pins (take 127 pins) prior common))
                            (pins (nthcdr 127 pins)))
                 (:instance stories260k-fit03-the-complete-released-final-divider-slot-writes-the-quotient-of-its-physical-saved-words
                            (work (take 127 pins)) (retire-pin (car (nthcdr 127 pins)))))
           :in-theory (union-theories '((:e natp) (:e <) (:e equal) (:e binary-+) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
