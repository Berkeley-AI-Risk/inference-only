(in-package "SV")
(include-book "source-head-slot-schedule"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(local (defthm s03-a-live-coordinate-cannot-stop-the-head-run-as-idle
  (implies (s03-head-live-cursor-p cursor) (equal (car cursor) 1))
  :hints (("Goal" :in-theory (enable s03-head-live-cursor-p)))))

(local (defthmd s03-each-configured-edge-uses-the-work-observer-successor
  (equal (mv-nth 0 (s03-configured-source-edge prior pins common))
         (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common))))
  :hints (("Goal" :use ((:instance s03-work-projection-preserves-the-source-state
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-configured-source-edge) (theory 'minimal-theory))))))

(defthmd s03-head-observations-join-at-the-actual-configured-state-after-the-prefix
  (equal (s03-head-work-observations (append a b) prior common)
         (append (s03-head-work-observations a prior common)
                 (s03-head-work-observations b (s03-service-state-after-pins a prior common) common)))
  :hints (("Goal" :induct (s03-service-state-after-pins a prior common)
           :in-theory (e/d (s03-head-work-observations s03-service-state-after-pins
                            s03-each-configured-edge-uses-the-work-observer-successor)
                           (s03-work-edge s03-source-edge-environment s03-configured-source-edge)))))

(defthm stories260k-fit03-a-released-head-history-splits-at-any-prefix-within-the-cursor-budget
  (b* ((cursor (s03-head-saved-cursor prior))
       (mid (s03-service-state-after-pins a prior common))
       ((mv & & whole-released) (s03-run-measured-head-score-clocks (append a b) prior common))
       ((mv & & prefix-released) (s03-run-measured-head-score-clocks a prior common))
       ((mv & & suffix-released) (s03-run-measured-head-score-clocks b mid common)))
    (implies (and (s03-head-live-cursor-p cursor) (equal (s03-core-saved-fault prior) 0)
                  (<= (len a) (s03-head-clocks-left cursor)))
      (equal whole-released (and prefix-released suffix-released))))
  :hints (("Goal" :induct (s03-service-state-after-pins a prior common)
           :in-theory (e/d (s03-service-state-after-pins s03-run-measured-head-score-clocks
                            s03-each-configured-edge-uses-the-work-observer-successor)
                           (s03-work-edge s03-source-edge-environment s03-configured-source-edge s03-head-saved-cursor
                            s03-head-live-cursor-p s03-core-saved-fault s03-head-clocks-left s03-head-score-clock
                            s03-head-reset-released-and-not-cancelled-p)))
          ("Subgoal *1/2"
           :use ((:instance s03-released-source-head-edge-refines-the-extracted-score-order-clock (pins (car a)))
                 (:instance stories260k-fit03-extracted-head-clock-decreases-the-budget-and-advances-score-order
                            (cursor (s03-head-saved-cursor prior))))
           :cases ((equal (s03-head-clocks-left (s03-head-saved-cursor prior)) 1))
           :in-theory (e/d (s03-head-budget-and-score-count-correct-p s03-service-state-after-pins
                            s03-run-measured-head-score-clocks s03-each-configured-edge-uses-the-work-observer-successor len)
                           (s03-work-edge s03-source-edge-environment s03-configured-source-edge s03-head-saved-cursor
                            s03-head-live-cursor-p s03-core-saved-fault s03-head-clocks-left s03-head-score-clock
                            s03-head-reset-released-and-not-cancelled-p)))
          ("Subgoal *1/1" :in-theory (enable s03-head-live-cursor-p)))
  :rule-classes nil)
