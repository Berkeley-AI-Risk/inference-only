(in-package "SV")
(include-book "source-head-score-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-result-commit"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/last" :dir :system))

(local (defthmd s03-an-edge-sampled-with-the-core-busy-uses-released-score-capture-controls
  (b* (((mv & pre &) (s03-source-edge env)))
    (implies (and (equal (svex-env-lookup "rst_n" pre) 1)
                  (equal (svex-env-lookup "clear" pre) 0)
                  (equal (svex-env-lookup "core_busy" pre) 1)
                  (bitp (svex-env-lookup "score_write" pre)))
      (s03-released-score-input-p (s03-measured-paths *s03-sampler-service-paths* pre))))
  :hints (("Goal"
           :use (stories260k-fit03-a-measured-busy-core-disables-the-physical-sampler-seed-write)
            :in-theory (union-theories '(s03-released-score-input-p s03-measured-paths bitp len (:e len) (:e svar) (:e binary-+)
                                        car-cons cdr-cons (:e consp) (:e endp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-busy-core-interface-has-the-released-reset-and-clear-contacts
  (let* ((pre (mv-nth 1 (s03-work-edge env)))
         (source (mv-nth 1 (s03-source-edge env))))
    (implies (and (equal (s03-head-contact "busy" pre) 1)
                  (s03-head-reset-released-and-not-cancelled-p pre))
      (and (equal (svex-env-lookup "rst_n" source) 1)
           (equal (svex-env-lookup "clear" source) 0)
           (equal (svex-env-lookup "core_busy" source) 1))))
  :hints (("Goal"
           :use (s03-the-measured-core-busy-clear-and-reset-aliases-follow-the-service-contacts
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths '("rst_n" "clear" "core_busy"))))
           :in-theory (union-theories '(s03-head-reset-released-and-not-cancelled-p s03-head-contact s03-measured-paths
                                        (:e s03-known-measured-paths-p) (:e svar) cons-equal car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-live-saved-head-cursor-is-observed-as-busy
  (implies (s03-head-live-cursor-p (s03-head-saved-cursor prior))
    (equal (s03-head-contact "busy" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))) 1))
  :hints (("Goal"
           :use (stories260k-fit03-observed-head-cursor-reads-the-saved-state-before-and-after-the-edge)
           :in-theory (union-theories '(s03-head-live-cursor-p s03-head-contact s03-measured-paths (:e svar) car-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-head-score-strobe-and-row-are-the-binary-sampler-write-contacts
  (let ((input (s03-measured-paths *s03-sampler-service-paths* (mv-nth 1 (s03-source-edge env)))))
    (implies (equal (s03-measured-paths *s03-observed-score-index-paths* (mv-nth 1 (s03-work-edge env)))
                    (list write row))
      (and (equal (car (cddddr input)) write) (equal (cadr (cddddr input)) row)
           (equal (svex-env-lookup "score_write" (mv-nth 1 (s03-source-edge env))) write))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-observed-score-index-paths*)))
           :in-theory (union-theories '(s03-measured-paths (:e s03-known-measured-paths-p) (:e svar) cons-equal car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-score-write-to-the-final-row-consumes-the-last-head-clock
  (implies (and (s03-head-live-cursor-p cursor)
                (equal (cadr cursor) 99) (equal (nth 2 cursor) 7) (equal (nth 3 cursor) 511) (equal (nth 4 cursor) 63))
    (equal (s03-head-clocks-left cursor) 1))
  :hints (("Goal" :in-theory (enable s03-head-live-cursor-p s03-head-clocks-left nth)))))

(defthmd s03-a-released-head-edge-supplies-binary-score-controls-and-the-last-row-strobe
  (b* ((env (s03-source-edge-environment prior pins common))
       (pre (mv-nth 1 (s03-work-edge env)))
       (cursor (s03-head-saved-cursor prior))
       (input (s03-measured-paths *s03-sampler-service-paths* (mv-nth 1 (s03-source-edge env)))))
    (implies (and (s03-head-live-cursor-p cursor) (equal (s03-core-saved-fault prior) 0)
                  (s03-head-reset-released-and-not-cancelled-p pre))
      (and (s03-released-score-input-p input)
           (implies (and (equal (car (cddddr input)) 1) (equal (cadr (cddddr input)) 511))
             (equal (s03-head-clocks-left cursor) 1)))))
  :hints (("Goal"
           :use (s03-a-live-saved-head-cursor-is-observed-as-busy
                 stories260k-fit03-a-released-live-head-edge-defines-the-physical-score-strobe-and-row
                 (:instance s03-the-busy-core-interface-has-the-released-reset-and-clear-contacts
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-a-head-score-strobe-and-row-are-the-binary-sampler-write-contacts
                            (env (s03-source-edge-environment prior pins common))
                            (row (nth 3 (s03-head-saved-cursor prior)))
                            (write (if (and (equal (cadr (s03-head-saved-cursor prior)) 99)
                                            (equal (nth 2 (s03-head-saved-cursor prior)) 7)
                                            (equal (nth 4 (s03-head-saved-cursor prior)) 63)) 1 0)))
                 (:instance s03-an-edge-sampled-with-the-core-busy-uses-released-score-capture-controls
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-a-score-write-to-the-final-row-consumes-the-last-head-clock
                            (cursor (s03-head-saved-cursor prior))))
           :in-theory (union-theories '((:e bitp) (:e equal)) (theory 'minimal-theory)))))

(defthm stories260k-fit03-a-released-live-head-history-supplies-the-physical-score-capture-controls
  (b* (((mv & & released) (s03-run-measured-head-score-clocks pins prior common))
       (cursor (s03-head-saved-cursor prior)))
    (implies (and (s03-head-live-cursor-p cursor) (equal (s03-core-saved-fault prior) 0)
                  released (<= (len pins) (s03-head-clocks-left cursor)))
      (s03-score-capture-controls-valid-p (s03-sampler-contact-history pins prior common))))
  :hints (("Goal" :induct (s03-run-measured-head-score-clocks pins prior common)
           :in-theory (disable s03-work-edge s03-source-edge s03-source-edge-environment s03-head-score-clock
                               s03-head-saved-cursor s03-head-live-cursor-p s03-head-clocks-left s03-core-saved-fault
                               s03-head-reset-released-and-not-cancelled-p s03-released-score-input-p s03-measured-paths))
          ("Subgoal *1/2"
           :use ((:instance s03-a-released-head-edge-supplies-binary-score-controls-and-the-last-row-strobe (pins (car pins)))
                 (:instance s03-released-source-head-edge-refines-the-extracted-score-order-clock (pins (car pins)))
                 (:instance stories260k-fit03-extracted-head-clock-decreases-the-budget-and-advances-score-order
                            (cursor (s03-head-saved-cursor prior)))
                 (:instance s03-work-projection-preserves-the-source-state
                            (env (s03-source-edge-environment prior (car pins) common))))
           :cases ((consp (cdr pins)))
           :in-theory (e/d (s03-configured-source-edge s03-head-budget-and-score-count-correct-p)
                            (s03-work-edge s03-source-edge s03-source-edge-environment s03-head-score-clock
                             s03-head-saved-cursor s03-head-live-cursor-p s03-head-clocks-left s03-core-saved-fault
                             s03-head-reset-released-and-not-cancelled-p s03-released-score-input-p s03-measured-paths)))
          ("Subgoal *1/1" :in-theory (enable s03-head-live-cursor-p)))
  :rule-classes nil)
