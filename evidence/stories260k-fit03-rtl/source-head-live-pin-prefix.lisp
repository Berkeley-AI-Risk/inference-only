(in-package "SV")
(include-book "source-head-clock-offsets"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-head-work-edge-and-configured-service-edge-share-their-saved-successor
  (equal (mv-nth 0 (s03-configured-source-edge prior pins common))
         (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common))))
  :hints (("Goal"
           :use ((:instance s03-work-projection-preserves-the-source-state
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-configured-source-edge) (theory 'minimal-theory))))))

(defthm stories260k-fit03-released-head-observation-prefixes-within-budget-reach-the-actual-saved-state
  (let ((cursor (s03-head-saved-cursor prior)))
    (implies (and (s03-head-live-cursor-p cursor) (equal (s03-core-saved-fault prior) 0)
                  (<= (len pins) (s03-head-clocks-left cursor))
                  (mv-nth 2 (s03-run-measured-head-score-clocks pins prior common)))
      (equal (mv-nth 0 (s03-run-measured-head-score-clocks pins prior common))
             (s03-service-state-after-pins pins prior common))))
  :hints (("Goal"
           :induct (s03-run-measured-head-score-clocks pins prior common)
           :in-theory (e/d (s03-service-state-after-pins s03-run-measured-head-score-clocks
                            s03-the-head-work-edge-and-configured-service-edge-share-their-saved-successor)
                           (s03-work-edge s03-source-edge-environment s03-configured-source-edge
                            s03-head-score-clock s03-head-saved-cursor s03-core-saved-fault
                            s03-head-live-cursor-p s03-head-clocks-left
                            s03-measured-head-score-index s03-head-reset-released-and-not-cancelled-p)))
          ("Subgoal *1/2"
           :use ((:instance s03-released-source-head-edge-refines-the-extracted-score-order-clock (pins (car pins)))
                 (:instance stories260k-fit03-extracted-head-clock-decreases-the-budget-and-advances-score-order
                            (cursor (s03-head-saved-cursor prior))))
           :cases ((equal (s03-head-clocks-left (s03-head-saved-cursor prior)) 1))
           :in-theory (e/d (s03-head-budget-and-score-count-correct-p s03-service-state-after-pins
                            s03-run-measured-head-score-clocks len
                            s03-the-head-work-edge-and-configured-service-edge-share-their-saved-successor)
                           (s03-work-edge s03-source-edge-environment s03-configured-source-edge
                            s03-head-score-clock s03-head-saved-cursor s03-core-saved-fault
                            s03-head-live-cursor-p s03-head-clocks-left
                            s03-measured-head-score-index s03-head-reset-released-and-not-cancelled-p)))
          ("Subgoal *1/1" :in-theory (enable s03-head-live-cursor-p)))
  :rule-classes nil)
