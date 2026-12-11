(in-package "SV")
(include-book "source-head-capture-run"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/last" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-released-head-prefix-within-budget-ends-at-the-actual-state-after-the-input-history
  (b* (((mv last & released) (s03-run-measured-head-score-clocks pins prior common))
       (cursor (s03-head-saved-cursor prior)))
    (implies (and (s03-head-live-cursor-p cursor) (equal (s03-core-saved-fault prior) 0)
                  released (<= (len pins) (s03-head-clocks-left cursor)))
      (equal last (s03-service-state-after-pins pins prior common))))
  :hints (("Goal" :induct (s03-run-measured-head-score-clocks pins prior common)
           :in-theory (disable s03-work-edge s03-source-edge s03-source-edge-environment s03-head-score-clock
                               s03-head-saved-cursor s03-head-live-cursor-p s03-head-clocks-left s03-core-saved-fault
                               s03-head-reset-released-and-not-cancelled-p s03-measured-head-score-index))
          ("Subgoal *1/2"
           :use ((:instance s03-released-source-head-edge-refines-the-extracted-score-order-clock (pins (car pins)))
                 (:instance stories260k-fit03-extracted-head-clock-decreases-the-budget-and-advances-score-order
                            (cursor (s03-head-saved-cursor prior)))
                 (:instance s03-work-projection-preserves-the-source-state
                            (env (s03-source-edge-environment prior (car pins) common))))
           :cases ((consp (cdr pins)))
           :in-theory (e/d (s03-configured-source-edge s03-head-budget-and-score-count-correct-p)
                            (s03-work-edge s03-source-edge s03-source-edge-environment s03-head-score-clock
                             s03-head-saved-cursor s03-head-live-cursor-p s03-head-clocks-left s03-core-saved-fault
                             s03-head-reset-released-and-not-cancelled-p s03-measured-head-score-index)))
          ("Subgoal *1/1" :in-theory (enable s03-head-live-cursor-p)))))

(local (defthmd s03-the-last-nonempty-observation-is-the-final-physical-sampler-state
  (implies (consp pins)
    (equal (car (last (s03-sampler-saved-state-history pins prior common)))
           (s03-service-sampler-state (s03-service-state-after-pins pins prior common))))
  :hints (("Goal"
           :induct (s03-service-state-after-pins pins prior common)
           :in-theory (enable s03-sampler-saved-state-history s03-service-state-after-pins last))
          ("Subgoal *1/2" :cases ((consp (cdr pins))) :in-theory (disable s03-configured-source-edge
                                                                         s03-service-sampler-state)))))

(local (defthmd s03-a-nonempty-configured-history-has-at-least-one-observed-sampler-contact
  (implies (consp pins)
    (consp (s03-sampler-contact-history pins prior common)))
  :hints (("Goal"
           :expand ((s03-sampler-contact-history pins prior common))
           :in-theory (union-theories '(endp atom) (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-complete-released-logit-head-parks-the-core-and-prepares-the-observed-scores
  (b* (((mv & & released) (s03-run-measured-head-score-clocks pins prior common))
       (last (s03-service-state-after-pins pins prior common))
       (saved (s03-service-sampler-state prior)) (after (s03-service-sampler-state last))
       (scores (s03-sampler-observed-write-scores (s03-sampler-contact-history pins prior common))))
    (implies (and (equal (len pins) 266240)
                  (equal (s03-head-saved-cursor prior) '(1 98 0 0 0 0))
                  (equal (s03-core-saved-fault prior) 0) released
                  (equal (car saved) 0) (s03-score-words-p scores)
                  (unsigned-byte-p 64 (nth 13 after)) (unsigned-byte-p 64 (nth 14 after)))
      (and (equal (car (s03-head-saved-cursor last)) 0)
           (s03-local-sampling-entry-p scores after))))
  :hints (("Goal"
           :use (s03-a-released-head-prefix-within-budget-ends-at-the-actual-state-after-the-input-history
                 s03-the-last-nonempty-observation-is-the-final-physical-sampler-state
                 s03-a-nonempty-configured-history-has-at-least-one-observed-sampler-contact
                 stories260k-fit03-the-entire-released-logit-head-emits-all-512-score-indices-in-order
                 stories260k-fit03-the-complete-source-head-delivers-the-512-ordered-indices-to-the-sampler
                 stories260k-fit03-a-released-live-head-history-supplies-the-physical-score-capture-controls
                 stories260k-fit03-the-complete-measured-score-window-establishes-the-numerical-sampler-entry)
           :in-theory (union-theories '((:e s03-head-live-cursor-p) (:e s03-head-clocks-left)
                                        acl2::len-when-atom (:e <) (:e equal) car-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
