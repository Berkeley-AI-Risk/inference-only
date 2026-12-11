(in-package "SV")
(include-book "source-head-slot-trace"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-normalization-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-framed-read-of-another-row-uses-the-actual-configured-state
  (equal (mv-nth 0 (s03-configured-source-edge prior pins common))
         (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common))))
  :hints (("Goal" :use ((:instance s03-work-projection-preserves-the-source-state
                             (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-configured-source-edge) (theory 'minimal-theory))))))

(defun s03-head-observations-never-retire-to-row-p (observations probe)
  (if (endp observations) t
    (and (or (not (equal (s03-head-contact "age" (car observations)) 7))
             (not (equal (s03-head-contact "ii" (car observations)) probe)))
         (s03-head-observations-never-retire-to-row-p (cdr observations) probe))))

(local (defthmd s03-a-released-clock-which-does-not-retire-to-the-probed-row-preserves-its-physical-word
  (b* (((mv out pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (cursor (s03-head-saved-cursor prior)))
    (implies (and (s03-head-live-cursor-p cursor) (equal (s03-core-saved-fault prior) 0)
                  (s03-head-reset-released-and-not-cancelled-p pre) (unsigned-byte-p 9 probe)
                  (s03-head-observations-never-retire-to-row-p (list pre) probe))
      (equal (s03-physical-logit-row probe out) (s03-physical-logit-row probe prior))))
  :hints (("Goal"
           :use (s03-a-released-valid-head-edge-exposes-the-saved-row-and-column-and-widths
                 (:instance stories260k-fit03-a-configured-head-clock-frames-normalization-and-all-unwritten-logit-rows
                            (pc (nth 1 (s03-head-saved-cursor prior))) (age (nth 2 (s03-head-saved-cursor prior)))
                            (row (nth 3 (s03-head-saved-cursor prior))) (column (nth 4 (s03-head-saved-cursor prior))) (norm-col 0)))
           :in-theory (e/d (s03-head-observations-never-retire-to-row-p s03-released-head-state-p
                            s03-head-contact s03-measured-paths)
                           (s03-work-edge s03-head-saved-cursor s03-core-saved-fault s03-head-live-cursor-p
                            s03-source-edge-environment s03-head-reset-released-and-not-cancelled-p
                            s03-physical-logit-row svex-env-lookup))))))

(defthm stories260k-fit03-a-released-head-prefix-preserves-every-physical-row-that-did-not-retire
  (b* ((cursor (s03-head-saved-cursor prior))
       (out (s03-service-state-after-pins pins prior common)))
    (implies (and (s03-head-live-cursor-p cursor) (equal (s03-core-saved-fault prior) 0)
                  (<= (len pins) (s03-head-clocks-left cursor))
                  (mv-nth 2 (s03-run-measured-head-score-clocks pins prior common))
                  (unsigned-byte-p 9 probe)
                  (s03-head-observations-never-retire-to-row-p (s03-head-work-observations pins prior common) probe))
      (equal (s03-physical-logit-row probe out) (s03-physical-logit-row probe prior))))
  :hints (("Goal"
           :induct (s03-run-measured-head-score-clocks pins prior common)
           :in-theory (e/d (s03-service-state-after-pins s03-head-work-observations s03-head-observations-never-retire-to-row-p
                            s03-a-framed-read-of-another-row-uses-the-actual-configured-state)
                           (s03-work-edge s03-head-saved-cursor s03-core-saved-fault s03-source-edge-environment
                            s03-head-live-cursor-p s03-head-clocks-left s03-physical-logit-row s03-configured-source-edge
                            s03-head-contact s03-head-score-clock s03-head-reset-released-and-not-cancelled-p)))
          ("Subgoal *1/2"
           :use ((:instance s03-a-released-clock-which-does-not-retire-to-the-probed-row-preserves-its-physical-word (pins (car pins)))
                 (:instance s03-released-source-head-edge-refines-the-extracted-score-order-clock (pins (car pins)))
                 (:instance stories260k-fit03-extracted-head-clock-decreases-the-budget-and-advances-score-order
                            (cursor (s03-head-saved-cursor prior))))
           :cases ((equal (s03-head-clocks-left (s03-head-saved-cursor prior)) 1))
           :in-theory (e/d (s03-head-budget-and-score-count-correct-p s03-service-state-after-pins s03-head-work-observations
                            s03-head-observations-never-retire-to-row-p s03-a-framed-read-of-another-row-uses-the-actual-configured-state len)
                           (s03-work-edge s03-head-saved-cursor s03-core-saved-fault s03-source-edge-environment
                            s03-head-live-cursor-p s03-head-clocks-left s03-physical-logit-row s03-configured-source-edge
                            s03-head-contact s03-head-score-clock s03-head-reset-released-and-not-cancelled-p)))
          ("Subgoal *1/1" :in-theory (enable s03-head-live-cursor-p)))
  :rule-classes nil)
