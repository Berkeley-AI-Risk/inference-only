(in-package "SV")
(include-book "source-head-configured-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-split-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(defthmd s03-an-eight-clock-released-clear-prefix-zeroes-its-row-and-advances-to-the-following-clear-or-mac
  (b* (((mv & & released) (s03-run-measured-head-score-clocks pins prior common))
       (out (s03-service-state-after-pins pins prior common)))
    (implies (and (equal (s03-head-saved-cursor prior) (list 1 98 0 row 0 0)) (unsigned-byte-p 9 row)
                  (equal (s03-core-saved-fault prior) 0) released (equal (len pins) 8)
                  (unsigned-byte-p 9 probe) (unsigned-byte-p 6 lane))
      (and (equal (s03-physical-logit-row probe out) (if (equal probe row) 0 (s03-physical-logit-row probe prior)))
           (equal (s03-physical-final-normalization-word lane out) (s03-physical-final-normalization-word lane prior))
           (equal (s03-core-saved-fault out) 0)
           (equal (s03-head-saved-cursor out) (if (equal row 511) '(1 99 0 0 0 0) (list 1 98 0 (1+ row) 0 0))))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-a-released-eight-clock-source-segment-exposes-one-complete-head-slot
                            (pc 98) (column 0))
                 (:instance stories260k-fit03-a-released-eight-clock-source-segment-passes-the-real-head-cursor-and-fault
                            (pc 98) (column 0))
                 (:instance stories260k-fit03-the-released-logit-clear-slot-writes-zero-and-preserves-every-other-row-and-lane
                            (age 0)))
           :in-theory (union-theories '(s03-head-next-slot-cursor (:e natp) (:e unsigned-byte-p) (:e binary-+) (:e <) (:e equal))
                                      (theory 'minimal-theory)))))

(local (defun s03-follow-the-eight-clock-clear-slots (count pins prior common row)
  (if (zp count) (list prior row)
    (s03-follow-the-eight-clock-clear-slots (1- count) (nthcdr 8 pins)
      (s03-service-state-after-pins (take 8 pins) prior common) common (1+ row)))))

(local (defthmd s03-the-configured-clear-phase-passes-the-actual-state-between-pin-segments
  (equal (s03-service-state-after-pins (append a b) prior common)
         (s03-service-state-after-pins b (s03-service-state-after-pins a prior common) common))
  :hints (("Goal" :induct (s03-service-state-after-pins a prior common)
           :in-theory (disable s03-configured-source-edge)))))

(local (defthm s03-the-clear-phase-split-keeps-the-two-physical-release-conditions-and-saved-endpoint
  (b* ((first (take 8 pins))
       (rest (nthcdr 8 pins))
       (mid (s03-service-state-after-pins first prior common)))
    (implies (and (equal (s03-head-saved-cursor prior) (list 1 98 0 row 0 0))
                  (unsigned-byte-p 9 row) (equal (s03-core-saved-fault prior) 0)
                  (true-listp pins) (<= 8 (len pins))
                  (mv-nth 2 (s03-run-measured-head-score-clocks pins prior common)))
      (and (equal (len first) 8)
           (equal (len rest) (- (len pins) 8))
           (true-listp rest)
           (mv-nth 2 (s03-run-measured-head-score-clocks first prior common))
           (mv-nth 2 (s03-run-measured-head-score-clocks rest mid common))
           (equal (s03-service-state-after-pins rest mid common)
                  (s03-service-state-after-pins pins prior common)))))
  :hints (("Goal"
           :use ((:instance acl2::append-of-take-and-nthcdr (n 8) (x pins))
                 (:instance s03-head-slot-entry-has-at-least-eight-clocks-left (pc 98) (column 0))
                 (:instance stories260k-fit03-a-released-head-history-splits-at-any-prefix-within-the-cursor-budget
                            (a (take 8 pins)) (b (nthcdr 8 pins)))
                 (:instance s03-the-configured-clear-phase-passes-the-actual-state-between-pin-segments
                            (a (take 8 pins)) (b (nthcdr 8 pins))))
           :in-theory (e/d (acl2::len-of-take acl2::len-of-nthcdr acl2::true-listp-of-nthcdr)
                           (s03-run-measured-head-score-clocks s03-service-state-after-pins
                            s03-head-saved-cursor s03-core-saved-fault s03-head-live-cursor-p s03-head-clocks-left
                            take nthcdr))))
  :rule-classes nil))

(defthm stories260k-fit03-the-released-logit-clear-phase-zeroes-every-remaining-row-and-frames-the-final-normalization
  (b* (((mv & & released) (s03-run-measured-head-score-clocks pins prior common))
       (out (s03-service-state-after-pins pins prior common)))
    (implies (and (equal (s03-head-saved-cursor prior) (list 1 98 0 row 0 0)) (unsigned-byte-p 9 row)
                  (equal (s03-core-saved-fault prior) 0) released (equal (len pins) (* 8 count))
                  (posp count) (equal (+ count row) 512) (true-listp pins)
                  (unsigned-byte-p 9 probe) (unsigned-byte-p 6 lane))
      (and (equal (s03-physical-logit-row probe out) (if (<= row probe) 0 (s03-physical-logit-row probe prior)))
           (equal (s03-physical-final-normalization-word lane out) (s03-physical-final-normalization-word lane prior))
           (equal (s03-core-saved-fault out) 0)
           (equal (s03-head-saved-cursor out) '(1 99 0 0 0 0)))))
  :hints (("Goal"
           :induct (s03-follow-the-eight-clock-clear-slots count pins prior common row)
           :in-theory (e/d (posp unsigned-byte-p integer-range-p acl2::take-of-len-free)
                           (s03-run-measured-head-score-clocks s03-service-state-after-pins s03-head-saved-cursor
                            s03-core-saved-fault s03-physical-logit-row s03-physical-final-normalization-word take nthcdr)))
          ("Subgoal *1/2"
           :use (s03-the-clear-phase-split-keeps-the-two-physical-release-conditions-and-saved-endpoint
                 (:instance s03-an-eight-clock-released-clear-prefix-zeroes-its-row-and-advances-to-the-following-clear-or-mac
                            (pins (take 8 pins))))
           :cases ((equal count 1))))
  :rule-classes nil)
