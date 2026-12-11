(in-package "SV")
(include-book "source-head-scratch-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-score-order"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm s03-a-live-head-cursor-has-the-actual-two-block-coordinate-shape
  (let ((pc (cadr cursor)) (age (nth 2 cursor)) (row (nth 3 cursor)) (column (nth 4 cursor)))
    (implies (s03-head-live-cursor-p cursor)
      (and (equal cursor (list 1 pc age row column 0))
           (or (equal pc 98) (equal pc 99))
           (unsigned-byte-p 3 age) (unsigned-byte-p 9 row) (unsigned-byte-p 6 column)
           (or (equal pc 99) (equal column 0)))))
  :hints (("Goal" :in-theory (enable s03-head-live-cursor-p len true-listp nth)))
  :rule-classes nil))

(defthmd s03-a-released-valid-head-edge-exposes-the-saved-row-and-column-and-widths
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (cursor (s03-head-saved-cursor prior))
       (pc (cadr cursor)) (age (nth 2 cursor)) (row (nth 3 cursor)) (column (nth 4 cursor)))
    (implies (and (s03-head-live-cursor-p cursor) (equal (s03-core-saved-fault prior) 0)
                  (s03-head-reset-released-and-not-cancelled-p pre))
      (and (s03-released-head-state-p pre pc age row column)
           (or (equal pc 98) (equal pc 99))
           (unsigned-byte-p 3 age) (unsigned-byte-p 9 row) (unsigned-byte-p 6 column)
           (or (equal pc 99) (equal column 0)))))
  :hints (("Goal"
           :use (stories260k-fit03-observed-head-cursor-reads-the-saved-state-before-and-after-the-edge
                 s03-measured-head-fault-is-the-saved-flag-on-the-pre-edge
                 (:instance s03-a-live-head-cursor-has-the-actual-two-block-coordinate-shape
                            (cursor (s03-head-saved-cursor prior))))
           :in-theory (union-theories '(s03-released-head-state-p s03-head-reset-released-and-not-cancelled-p)
                                      (theory 'minimal-theory)))))

(defthmd s03-a-released-live-head-edge-preserves-every-saved-normalization-word
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (and (s03-head-live-cursor-p (s03-head-saved-cursor prior))
                  (equal (s03-core-saved-fault prior) 0)
                  (s03-head-reset-released-and-not-cancelled-p pre)
                  (unsigned-byte-p 6 norm-col))
      (equal (s03-physical-final-normalization-word norm-col next)
             (s03-physical-final-normalization-word norm-col prior))))
  :hints (("Goal"
           :use (s03-a-released-valid-head-edge-exposes-the-saved-row-and-column-and-widths
                 (:instance stories260k-fit03-a-configured-head-clock-frames-normalization-and-all-unwritten-logit-rows
                            (pc (cadr (s03-head-saved-cursor prior))) (age (nth 2 (s03-head-saved-cursor prior)))
                            (row (nth 3 (s03-head-saved-cursor prior))) (column (nth 4 (s03-head-saved-cursor prior)))
                            (probe 0)))
           :in-theory (union-theories '((:e unsigned-byte-p)) (theory 'minimal-theory)))))

(defthm stories260k-fit03-the-released-vocabulary-head-keeps-all-normalization-words-from-its-entry
  (b* (((mv last & released) (s03-run-measured-head-score-clocks pins prior common)))
    (implies (and (s03-head-live-cursor-p (s03-head-saved-cursor prior))
                  (equal (s03-core-saved-fault prior) 0) released (unsigned-byte-p 6 norm-col))
      (equal (s03-physical-final-normalization-word norm-col last)
             (s03-physical-final-normalization-word norm-col prior))))
  :hints (("Goal" :induct (s03-run-measured-head-score-clocks pins prior common)
           :in-theory (disable s03-work-edge s03-source-edge-environment s03-head-score-clock
                               s03-core-saved-fault s03-head-saved-cursor s03-head-live-cursor-p
                               s03-head-reset-released-and-not-cancelled-p s03-physical-final-normalization-word))
          ("Subgoal *1/2"
           :use ((:instance s03-a-released-live-head-edge-preserves-every-saved-normalization-word (pins (car pins)))
                 (:instance s03-released-source-head-edge-refines-the-extracted-score-order-clock (pins (car pins)))
                 (:instance stories260k-fit03-extracted-head-clock-decreases-the-budget-and-advances-score-order
                            (cursor (s03-head-saved-cursor prior))))
           :cases ((equal (s03-head-clocks-left (s03-head-saved-cursor prior)) 1))
           :in-theory (e/d (s03-head-budget-and-score-count-correct-p)
                           (s03-work-edge s03-source-edge-environment s03-head-score-clock s03-head-saved-cursor
                            s03-head-live-cursor-p s03-core-saved-fault s03-head-clock-agrees-p s03-head-clocks-left
                            s03-head-reset-released-and-not-cancelled-p s03-physical-final-normalization-word))))
  :rule-classes nil)
