(in-package "SV")
(include-book "source-head-slot-schedule"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthm stories260k-fit03-the-actual-released-head-prefix-advances-the-cursor-by-its-exact-clock-length
  (b* ((entry (s03-head-saved-cursor prior))
       (out (s03-service-state-after-pins pins prior common))
       (cursor (s03-head-saved-cursor out))
       (left (- (s03-head-clocks-left entry) (len pins))))
    (implies (and (s03-head-live-cursor-p entry) (equal (s03-core-saved-fault prior) 0)
                  (<= (len pins) (s03-head-clocks-left entry))
                  (mv-nth 2 (s03-run-measured-head-score-clocks pins prior common)))
      (and (equal (s03-head-clocks-left cursor) left)
           (equal (s03-core-saved-fault out) 0)
           (if (equal left 0) (equal cursor '(0 99 0 0 0 0)) (s03-head-live-cursor-p cursor)))))
  :hints (("Goal"
           :induct (s03-run-measured-head-score-clocks pins prior common)
           :in-theory (e/d (s03-service-state-after-pins s03-configured-source-edge)
                           (s03-head-live-cursor-p s03-head-score-clock s03-head-saved-cursor s03-head-clocks-left
                            s03-source-edge s03-source-edge-environment s03-work-edge s03-core-saved-fault
                            s03-measured-head-score-index s03-head-reset-released-and-not-cancelled-p)))
          ("Subgoal *1/2"
           :use ((:instance s03-released-source-head-edge-refines-the-extracted-score-order-clock (pins (car pins)))
                 (:instance s03-work-projection-preserves-the-source-state
                            (env (s03-source-edge-environment prior (car pins) common)))
                 (:instance stories260k-fit03-extracted-head-clock-decreases-the-budget-and-advances-score-order
                            (cursor (s03-head-saved-cursor prior))))
           :cases ((equal (s03-head-clocks-left (s03-head-saved-cursor prior)) 1))
           :in-theory (e/d (s03-head-budget-and-score-count-correct-p s03-service-state-after-pins s03-configured-source-edge
                            s03-run-measured-head-score-clocks len)
                           (s03-head-live-cursor-p s03-head-score-clock s03-head-saved-cursor s03-head-clocks-left
                            s03-source-edge s03-source-edge-environment s03-work-edge s03-core-saved-fault
                            s03-measured-head-score-index s03-head-reset-released-and-not-cancelled-p)))
          ("Subgoal *1/1" :in-theory (enable s03-head-live-cursor-p s03-head-clocks-left)))
  :rule-classes nil)

(local (defthm s03-two-bounded-eight-clock-tuple-counters-are-equal-when-their-offsets-match
  (implies (and (integerp a) (integerp b) (unsigned-byte-p 3 age1) (unsigned-byte-p 3 age2)
                (equal (+ (* 8 a) age1) (+ (* 8 b) age2)))
    (and (equal a b) (equal age1 age2)))
  :hints (("Goal" :cases ((< a b) (< b a)) :in-theory (enable unsigned-byte-p integer-range-p)))
  :rule-classes nil))

(local (defthm s03-two-bounded-vocabulary-row-offsets-determine-the-same-row-column-and-age
  (implies (and (integerp a) (integerp b) (unsigned-byte-p 3 age1) (unsigned-byte-p 3 age2)
                (unsigned-byte-p 6 lane1) (unsigned-byte-p 6 lane2)
                (equal (+ (* 512 a) (* 8 lane1) age1) (+ (* 512 b) (* 8 lane2) age2)))
    (and (equal a b) (equal lane1 lane2) (equal age1 age2)))
  :hints (("Goal"
           :cases ((< a b) (< b a))
           :use ((:instance s03-two-bounded-eight-clock-tuple-counters-are-equal-when-their-offsets-match
                            (a lane1) (b lane2)))
           :in-theory (enable unsigned-byte-p integer-range-p)))
  :rule-classes nil))

(defthm stories260k-fit03-the-head-clock-budget-identifies-the-physical-clear-and-mac-coordinates
  (implies (and (s03-head-live-cursor-p cursor) (unsigned-byte-p 9 row) (unsigned-byte-p 3 age))
    (and (implies (equal (s03-head-clocks-left cursor) (- 266240 (+ (* 8 row) age)))
           (equal cursor (list 1 98 age row 0 0)))
         (implies (and (unsigned-byte-p 6 lane)
                       (equal (s03-head-clocks-left cursor) (- 262144 (+ (* 512 row) (* 8 lane) age))))
           (equal cursor (list 1 99 age row lane 0)))))
  :hints (("Goal"
           :use ((:instance s03-two-bounded-eight-clock-tuple-counters-are-equal-when-their-offsets-match
                            (a row) (b (nth 3 cursor)) (age1 age) (age2 (nth 2 cursor)))
                 (:instance s03-two-bounded-vocabulary-row-offsets-determine-the-same-row-column-and-age
                            (a row) (b (nth 3 cursor)) (age1 age) (age2 (nth 2 cursor)) (lane1 lane) (lane2 (nth 4 cursor))))
           :in-theory (enable s03-head-live-cursor-p s03-head-clocks-left unsigned-byte-p integer-range-p len nth)))
  :rule-classes nil)
