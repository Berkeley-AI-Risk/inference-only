(in-package "SV")
(include-book "source-head-sampler-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-work-contact-projection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-a-measured-sampler-score-index (input)
  (if (equal (car (cddddr input)) 1) (list (cadr (cddddr input))) nil))

(local (defthmd s03-the-score-strobe-and-index-are-shared-between-the-head-and-sampler-observers
  (b* (((mv & work-pre &) (s03-work-edge env))
       ((mv & source-pre &) (s03-source-edge env)))
    (equal (s03-a-measured-sampler-score-index (s03-measured-paths *s03-sampler-service-paths* source-pre))
           (s03-measured-head-score-index work-pre)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths '("score_write" "score_index"))))
           :in-theory (union-theories '(s03-a-measured-sampler-score-index s03-measured-head-score-index
                                        s03-measured-paths car-cons cdr-cons cons-equal (:e s03-known-measured-paths-p)
                                        (:e equal) (:e consp) (:e not) (:e endp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-each-measured-score-index-list-distributes-over-the-input-history
  (equal (s03-sampler-observed-write-indices (cons input rest))
         (append (s03-a-measured-sampler-score-index input)
                 (s03-sampler-observed-write-indices rest)))
  :hints (("Goal" :in-theory (enable s03-sampler-observed-write-indices s03-a-measured-sampler-score-index)))))

(defthm stories260k-fit03-the-source-head-and-sampler-agree-on-the-score-index-history
  (b* (((mv & indices released) (s03-run-measured-head-score-clocks pins prior common))
       (cursor (s03-head-saved-cursor prior)))
    (implies (and (s03-head-live-cursor-p cursor) (equal (s03-core-saved-fault prior) 0)
                  released (<= (len pins) (s03-head-clocks-left cursor)))
      (equal (s03-sampler-observed-write-indices (s03-sampler-contact-history pins prior common)) indices)))
  :hints (("Goal" :induct (s03-run-measured-head-score-clocks pins prior common)
           :in-theory (e/d (s03-configured-source-edge
                            s03-each-measured-score-index-list-distributes-over-the-input-history)
                           (s03-work-edge s03-source-edge s03-head-saved-cursor s03-core-saved-fault
                            s03-head-live-cursor-p s03-head-clocks-left s03-head-reset-released-and-not-cancelled-p
                            s03-head-score-clock s03-source-edge-environment s03-measured-head-score-index
                            s03-sampler-observed-write-indices s03-measured-paths)))
          ("Subgoal *1/2"
           :use ((:instance s03-the-score-strobe-and-index-are-shared-between-the-head-and-sampler-observers
                            (env (s03-source-edge-environment prior (car pins) common)))
                 (:instance s03-work-projection-preserves-the-source-state
                            (env (s03-source-edge-environment prior (car pins) common)))
                 (:instance s03-released-source-head-edge-refines-the-extracted-score-order-clock (pins (car pins)))
                 (:instance stories260k-fit03-extracted-head-clock-decreases-the-budget-and-advances-score-order
                            (cursor (s03-head-saved-cursor prior))))
           :cases ((consp (cdr pins)))
           :in-theory (e/d (s03-head-budget-and-score-count-correct-p s03-configured-source-edge
                            s03-each-measured-score-index-list-distributes-over-the-input-history)
                           (s03-work-edge s03-source-edge s03-head-saved-cursor s03-core-saved-fault
                            s03-head-live-cursor-p s03-head-clocks-left s03-head-reset-released-and-not-cancelled-p
                            s03-head-score-clock s03-source-edge-environment s03-measured-head-score-index
                            s03-sampler-observed-write-indices s03-measured-paths)))
          ("Subgoal *1/1"
           :in-theory (e/d (s03-head-live-cursor-p) (s03-head-saved-cursor s03-source-edge s03-work-edge))))
  :rule-classes nil)

(defthm stories260k-fit03-the-complete-source-head-delivers-the-512-ordered-indices-to-the-sampler
  (b* (((mv & & released) (s03-run-measured-head-score-clocks pins prior common))
       (controls (s03-sampler-contact-history pins prior common))
       (indices (s03-sampler-observed-write-indices controls)))
    (implies (and (equal (len pins) 266240)
                  (equal (s03-head-saved-cursor prior) '(1 98 0 0 0 0))
                  (equal (s03-core-saved-fault prior) 0) released)
      (and (equal (len indices) 512) (s03-score-indices-in-order-p indices 0))))
  :hints (("Goal"
           :use (stories260k-fit03-the-source-head-and-sampler-agree-on-the-score-index-history
                 stories260k-fit03-the-entire-released-logit-head-emits-all-512-score-indices-in-order)
           :in-theory (union-theories '((:e s03-head-live-cursor-p) (:e s03-head-clocks-left) (:e <) (:e not) (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
