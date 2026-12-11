(in-package "SV")
(include-book "source-head-normalization-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-clear-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun s03-observed-head-coordinates-follow-the-cursor (observations cursor)
  (if (endp observations) t
    (b* (((mv following &) (s03-head-score-clock cursor)))
      (and (s03-head-live-cursor-p cursor)
           (s03-released-head-state-p (car observations) (nth 1 cursor) (nth 2 cursor) (nth 3 cursor) (nth 4 cursor))
           (s03-observed-head-coordinates-follow-the-cursor (cdr observations) following)))))

(defthm stories260k-fit03-released-source-head-prefixes-expose-every-scheduled-coordinate
  (let ((cursor (s03-head-saved-cursor prior)))
    (implies (and (s03-head-live-cursor-p cursor) (equal (s03-core-saved-fault prior) 0)
                  (<= (len pins) (s03-head-clocks-left cursor))
                  (mv-nth 2 (s03-run-measured-head-score-clocks pins prior common)))
      (s03-observed-head-coordinates-follow-the-cursor (s03-head-work-observations pins prior common) cursor)))
  :hints (("Goal"
           :induct (s03-run-measured-head-score-clocks pins prior common)
           :in-theory (e/d (s03-head-work-observations s03-observed-head-coordinates-follow-the-cursor)
                           (s03-head-live-cursor-p s03-head-score-clock s03-head-saved-cursor s03-head-clocks-left
                            s03-source-edge-environment s03-work-edge s03-core-saved-fault
                            s03-released-head-state-p s03-measured-head-score-index s03-head-reset-released-and-not-cancelled-p)))
          ("Subgoal *1/2"
           :use ((:instance s03-released-source-head-edge-refines-the-extracted-score-order-clock (pins (car pins)))
                 (:instance s03-a-released-valid-head-edge-exposes-the-saved-row-and-column-and-widths (pins (car pins)))
                 (:instance stories260k-fit03-extracted-head-clock-decreases-the-budget-and-advances-score-order
                            (cursor (s03-head-saved-cursor prior))))
           :cases ((equal (s03-head-clocks-left (s03-head-saved-cursor prior)) 1))
           :in-theory (e/d (s03-head-budget-and-score-count-correct-p s03-head-work-observations
                            s03-observed-head-coordinates-follow-the-cursor len)
                           (s03-head-live-cursor-p s03-head-score-clock s03-head-saved-cursor s03-head-clocks-left
                            s03-source-edge-environment s03-work-edge s03-core-saved-fault s03-measured-head-score-index
                            s03-released-head-state-p s03-head-reset-released-and-not-cancelled-p)))
          ("Subgoal *1/1" :in-theory (enable s03-head-live-cursor-p)))
  :rule-classes nil)

(defthmd s03-the-observed-head-work-list-has-one-record-per-configured-clock
  (equal (len (s03-head-work-observations pins prior common)) (len pins))
  :hints (("Goal" :induct (s03-head-work-observations pins prior common)
           :in-theory (e/d (s03-head-work-observations len) (s03-work-edge s03-source-edge-environment)))))

(defthmd s03-the-extracted-head-cursor-advances-only-the-age-until-clock-eight
  (implies (and (or (equal pc 98) (equal pc 99)) (natp age) (< age 7) (unsigned-byte-p 9 row)
                (unsigned-byte-p 6 col) (or (equal pc 99) (equal col 0)))
    (equal (mv-nth 0 (s03-head-score-clock (list 1 pc age row col 0)))
           (list 1 pc (1+ age) row col 0)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-extracted-head-clock-advances-the-logit-coordinate-and-score-strobe
                            (ii row) (jj col)))
           :in-theory (union-theories '(s03-head-score-clock s03-head-clock-agrees-p unsigned-byte-p integer-range-p natp
                                        mv-nth nth car-cons cdr-cons (:e equal) (:e binary-+) (:e zp) (:e expt))
                                      (theory 'minimal-theory)))))

(local (defun s03-follow-each-age-of-one-head-slot (observations age)
  (if (endp observations) age
    (s03-follow-each-age-of-one-head-slot (cdr observations) (1+ age)))))

(defthm stories260k-fit03-each-scheduled-eight-clock-head-slot-uses-one-row-and-column-through-retirement
  (let ((cursor (list 1 pc age row col 0)))
    (implies (and (s03-observed-head-coordinates-follow-the-cursor observations cursor)
                  (natp age) (equal (+ age (len observations)) 8)
                  (unsigned-byte-p 9 row) (unsigned-byte-p 6 col))
      (and (implies (and (equal pc 98) (equal col 0))
             (s03-released-logit-clear-observations-p observations age row))
           (implies (equal pc 99)
             (s03-released-tied-logit-observations-p observations age row col)))))
  :hints (("Goal" :induct (s03-follow-each-age-of-one-head-slot observations age)
           :in-theory (e/d (s03-observed-head-coordinates-follow-the-cursor
                            s03-released-logit-clear-observations-p s03-released-tied-logit-observations-p
                            s03-released-tied-logit-clock-p s03-the-extracted-head-cursor-advances-only-the-age-until-clock-eight
                            unsigned-byte-p integer-range-p natp len)
                           (s03-head-score-clock s03-released-head-state-p s03-head-live-cursor-p)))
          ("Subgoal *1/2"
           :expand ((:free (cursor) (s03-observed-head-coordinates-follow-the-cursor observations cursor)))
           :cases ((equal age 7))))
  :rule-classes nil)
