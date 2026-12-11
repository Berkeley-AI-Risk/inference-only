(in-package "SV")
(include-book "source-head-clock-offsets"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthm s03-head-slot-entry-has-at-least-eight-clocks-left
  (implies (and (unsigned-byte-p 9 row) (unsigned-byte-p 6 column)
                (or (and (equal pc 98) (equal column 0)) (equal pc 99)))
    (let ((entry (list 1 pc 0 row column 0)))
      (and (s03-head-live-cursor-p entry)
           (<= 8 (s03-head-clocks-left entry))
           (equal (s03-head-clocks-left entry)
                  (if (equal pc 98)
                      (- 266240 (* 8 row))
                    (- 262144 (+ (* 512 row) (* 8 column))))))))
  :hints (("Goal" :in-theory (enable s03-head-live-cursor-p s03-head-clocks-left
                                     unsigned-byte-p integer-range-p len nth)))
  :rule-classes nil)

(defthm stories260k-fit03-a-released-eight-clock-source-segment-exposes-one-complete-head-slot
  (let ((observations (s03-head-work-observations pins prior common)))
    (implies (and (equal (s03-head-saved-cursor prior) (list 1 pc 0 row column 0))
                  (unsigned-byte-p 9 row) (unsigned-byte-p 6 column)
                  (or (and (equal pc 98) (equal column 0)) (equal pc 99))
                  (equal (s03-core-saved-fault prior) 0)
                  (equal (len pins) 8)
                  (mv-nth 2 (s03-run-measured-head-score-clocks pins prior common)))
      (if (equal pc 98)
          (s03-released-logit-clear-observations-p observations 0 row)
        (s03-released-tied-logit-observations-p observations 0 row column))))
  :hints (("Goal"
           :use ((:instance s03-head-slot-entry-has-at-least-eight-clocks-left)
                 stories260k-fit03-released-source-head-prefixes-expose-every-scheduled-coordinate
                 s03-the-observed-head-work-list-has-one-record-per-configured-clock
                 (:instance stories260k-fit03-each-scheduled-eight-clock-head-slot-uses-one-row-and-column-through-retirement
                            (age 0) (col column)
                            (observations (s03-head-work-observations pins prior common))))
           :in-theory (union-theories '((:e natp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defund s03-head-next-slot-cursor (pc row column)
  (cond ((equal pc 98)
         (if (equal row 511) '(1 99 0 0 0 0)
           (list 1 98 0 (1+ row) 0 0)))
        ((< column 63) (list 1 99 0 row (1+ column) 0))
        ((< row 511) (list 1 99 0 (1+ row) 0 0))
        (t '(0 99 0 0 0 0))))

(local (defthm s03-the-prescribed-slot-successor-has-the-reduced-clock-budget
  (let* ((entry (list 1 pc 0 row column 0))
         (remaining (- (s03-head-clocks-left entry) 8))
         (expected (s03-head-next-slot-cursor pc row column)))
    (implies (and (unsigned-byte-p 9 row) (unsigned-byte-p 6 column)
                  (or (and (equal pc 98) (equal column 0)) (equal pc 99)))
      (and (equal (s03-head-clocks-left expected) remaining)
           (if (equal remaining 0)
               (equal expected '(0 99 0 0 0 0))
             (s03-head-live-cursor-p expected)))))
  :hints (("Goal"
           :in-theory (enable s03-head-next-slot-cursor s03-head-clocks-left s03-head-live-cursor-p
                              unsigned-byte-p integer-range-p len nth)))
  :rule-classes nil))

(local (defthm s03-two-live-head-cursors-with-the-same-budget-are-equal
  (implies (and (s03-head-live-cursor-p expected) (s03-head-live-cursor-p actual)
                (equal (s03-head-clocks-left expected) (s03-head-clocks-left actual)))
    (equal actual expected))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-head-clock-budget-identifies-the-physical-clear-and-mac-coordinates
                            (cursor actual) (age (nth 2 expected)) (row (nth 3 expected)) (lane (nth 4 expected))))
           :expand ((s03-head-live-cursor-p expected) (s03-head-clocks-left expected))
           :in-theory (e/d (unsigned-byte-p integer-range-p len nth)
                           (s03-head-live-cursor-p s03-head-clocks-left))))
  :rule-classes nil))

(defthm stories260k-fit03-a-released-eight-clock-source-segment-passes-the-real-head-cursor-and-fault
  (let* ((next (s03-service-state-after-pins pins prior common))
         (cursor (s03-head-saved-cursor next)))
    (implies (and (equal (s03-head-saved-cursor prior) (list 1 pc 0 row column 0))
                  (unsigned-byte-p 9 row) (unsigned-byte-p 6 column)
                  (or (and (equal pc 98) (equal column 0)) (equal pc 99))
                  (equal (s03-core-saved-fault prior) 0)
                  (equal (len pins) 8)
                  (mv-nth 2 (s03-run-measured-head-score-clocks pins prior common)))
      (and (equal (s03-core-saved-fault next) 0)
           (equal cursor (s03-head-next-slot-cursor pc row column)))))
  :hints (("Goal"
           :use (s03-head-slot-entry-has-at-least-eight-clocks-left
                 stories260k-fit03-the-actual-released-head-prefix-advances-the-cursor-by-its-exact-clock-length
                 s03-the-prescribed-slot-successor-has-the-reduced-clock-budget
                 (:instance s03-two-live-head-cursors-with-the-same-budget-are-equal
                            (expected (s03-head-next-slot-cursor pc row column))
                            (actual (s03-head-saved-cursor (s03-service-state-after-pins pins prior common)))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
