(in-package "SV")
(include-book "source-head-schedule"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defund s03-head-live-cursor-p (cursor)
  (b* (((list busy pc age row column depth) cursor))
    (and (true-listp cursor) (equal (len cursor) 6)
         (equal busy 1) (or (equal pc 98) (equal pc 99))
         (unsigned-byte-p 3 age) (unsigned-byte-p 9 row) (unsigned-byte-p 6 column)
         (or (equal pc 99) (equal column 0)) (equal depth 0))))

(defund s03-head-clocks-left (cursor)
  (b* (((list busy pc age row column &) cursor))
    (cond ((equal busy 0) 0)
          ((equal pc 98) (- (+ (* 512 64 8) (* 512 8)) (+ (* 8 row) age)))
          (t (- (* 512 64 8) (+ (* 512 row) (* 8 column) age))))))

(defund s03-head-scores-already-written (cursor)
  (cond ((equal (car cursor) 0) 512)
        ((equal (cadr cursor) 98) 0)
        (t (nth 3 cursor))))

(defund s03-head-score-clock (cursor)
  (b* (((list & pc age row column &) cursor)
       (controls (s03-head-observed-controls pc age row column))
       (next (s03-source-head-cursor-step pc age row column)))
    (mv next (if (equal (nth 4 controls) 1) (list (nth 5 controls)) nil))))

(defun s03-head-next-budget-and-score-index-p (pc age row column)
  (let* ((cursor (list 1 pc age row column 0))
         (row-end (or (equal pc 98) (equal column 63)))
         (next (cond ((< age 7) (list 1 pc (1+ age) row column 0))
                     ((not row-end) (list 1 99 0 row (1+ column) 0))
                     ((< row 511) (list 1 pc 0 (1+ row) 0 0))
                     (t (list (if (equal pc 98) 1 0) 99 0 0 0 0))))
         (remaining (s03-head-clocks-left cursor))
         (written (s03-head-scores-already-written cursor))
         (write (and (equal pc 99) (equal age 7) row-end)))
    (and (posp remaining)
         (equal (s03-head-clocks-left next) (1- remaining))
         (if (equal remaining 1) (equal next '(0 99 0 0 0 0)) (s03-head-live-cursor-p next))
         (equal (s03-head-scores-already-written next) (+ written (if write 1 0)))
         (implies write (equal row written)))))

(local (fgl::def-fgl-thm s03-clear-clock-budget-and-score-index
  (implies (and (unsigned-byte-p 3 age) (unsigned-byte-p 9 row))
           (s03-head-next-budget-and-score-index-p 98 age row 0))
  :rule-classes nil))

(local (fgl::def-fgl-thm s03-score-clock-budget-and-score-index
  (implies (and (unsigned-byte-p 3 age) (unsigned-byte-p 9 row) (unsigned-byte-p 6 column))
           (s03-head-next-budget-and-score-index-p 99 age row column))
  :rule-classes nil))

(local (defthm s03-live-head-cursor-is-its-six-measured-fields
  (implies (s03-head-live-cursor-p cursor)
    (equal cursor (list 1 (cadr cursor) (nth 2 cursor) (nth 3 cursor) (nth 4 cursor) 0)))
  :hints (("Goal" :in-theory (enable s03-head-live-cursor-p true-listp len nth)))
  :rule-classes nil))

(defund s03-head-budget-and-score-count-correct-p (cursor next rows)
  (let ((remaining (s03-head-clocks-left cursor))
        (written (s03-head-scores-already-written cursor)))
    (and (posp remaining)
         (equal (s03-head-clocks-left next) (1- remaining))
         (if (equal remaining 1) (equal next '(0 99 0 0 0 0)) (s03-head-live-cursor-p next))
         (equal (s03-head-scores-already-written next) (+ written (len rows)))
         (or (null rows) (equal rows (list written))))))

(local (defthm s03-head-clock-canonical-tuple-budget-and-index
  (implies (and (or (equal pc 98) (equal pc 99)) (unsigned-byte-p 3 age)
                (unsigned-byte-p 9 row) (unsigned-byte-p 6 column)
                (or (equal pc 99) (equal column 0)))
    (let ((cursor (list 1 pc age row column 0)))
      (mv-let (next rows) (s03-head-score-clock cursor)
        (s03-head-budget-and-score-count-correct-p cursor next rows))))
  :hints (("Goal"
           :use (s03-clear-clock-budget-and-score-index s03-score-clock-budget-and-score-index
                 (:instance stories260k-fit03-extracted-head-clock-advances-the-logit-coordinate-and-score-strobe
                            (ii row) (jj column)))
           :in-theory (union-theories '(s03-head-budget-and-score-count-correct-p
                                       s03-head-score-clock s03-head-clock-agrees-p s03-head-next-budget-and-score-index-p
                                       (:e len) len car-cons cdr-cons nth mv-nth (:e binary-+) (:e zp) (:e not) (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil))

(defthm stories260k-fit03-extracted-head-clock-decreases-the-budget-and-advances-score-order
  (implies (s03-head-live-cursor-p cursor)
    (mv-let (next rows) (s03-head-score-clock cursor)
      (s03-head-budget-and-score-count-correct-p cursor next rows)))
  :hints (("Goal"
           :use (s03-live-head-cursor-is-its-six-measured-fields
                 (:instance s03-head-clock-canonical-tuple-budget-and-index
                            (pc (cadr cursor)) (age (nth 2 cursor)) (row (nth 3 cursor)) (column (nth 4 cursor))))
           :in-theory (union-theories '(s03-head-live-cursor-p nth (:e zp) (:e binary-+) car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(local (defthm s03-live-head-score-count-is-natural
  (implies (s03-head-live-cursor-p cursor) (natp (s03-head-scores-already-written cursor)))
  :hints (("Goal" :in-theory (enable s03-head-live-cursor-p s03-head-scores-already-written
                                     unsigned-byte-p integer-range-p)))
  :rule-classes :type-prescription))

(local (defthm s03-live-head-has-positive-clock-budget
  (implies (s03-head-live-cursor-p cursor) (posp (s03-head-clocks-left cursor)))
  :hints (("Goal" :use stories260k-fit03-extracted-head-clock-decreases-the-budget-and-advances-score-order
           :in-theory (enable s03-head-budget-and-score-count-correct-p)))
  :rule-classes :type-prescription))

(local (defthm s03-live-head-cursor-has-busy-set
  (implies (s03-head-live-cursor-p cursor) (equal (car cursor) 1))
  :hints (("Goal" :in-theory (enable s03-head-live-cursor-p)))))

(defun s03-run-head-score-clocks (clocks cursor)
  (if (or (zp clocks) (equal (car cursor) 0)) (mv cursor nil)
    (mv-let (next rows) (s03-head-score-clock cursor)
      (mv-let (last later-rows) (s03-run-head-score-clocks (1- clocks) next)
        (mv last (append rows later-rows))))))

(defun s03-score-indices-in-order-p (indices first)
  (if (endp indices) t
    (and (equal (car indices) first)
         (s03-score-indices-in-order-p (cdr indices) (1+ first)))))

(defthm stories260k-fit03-each-extracted-head-prefix-uses-consecutive-score-indices
  (implies (s03-head-live-cursor-p cursor)
    (b* (((mv ending indices) (s03-run-head-score-clocks clocks cursor))
         (budget (s03-head-clocks-left cursor))
         (left (nfix (- budget (nfix clocks))))
         (first (s03-head-scores-already-written cursor)))
      (and (equal (s03-head-clocks-left ending) left)
           (if (equal left 0) (equal ending '(0 99 0 0 0 0)) (s03-head-live-cursor-p ending))
           (equal (s03-head-scores-already-written ending) (+ first (len indices)))
           (s03-score-indices-in-order-p indices first))))
  :hints (("Goal" :induct (s03-run-head-score-clocks clocks cursor)
           :in-theory (disable s03-head-score-clock s03-head-live-cursor-p s03-head-clocks-left
                               s03-head-scores-already-written))
          ("Subgoal *1/2"
           :in-theory (enable s03-head-budget-and-score-count-correct-p)
           :use stories260k-fit03-extracted-head-clock-decreases-the-budget-and-advances-score-order))
  :rule-classes nil)
