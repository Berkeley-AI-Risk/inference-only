(in-package "SV")
(include-book "source-head-row-macs"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-row-frame-work-observer-and-configured-edge-use-the-same-successor
  (equal (mv-nth 0 (s03-configured-source-edge prior pins common))
         (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common))))
  :hints (("Goal" :use ((:instance s03-work-projection-preserves-the-source-state
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-configured-source-edge) (theory 'minimal-theory))))))

(local (defun s03-follow-the-configured-mac-slot-for-a-row-frame (pins prior common age)
  (if (endp pins) (list prior age)
    (b* (((mv next & &) (s03-work-edge (s03-source-edge-environment prior (car pins) common))))
      (s03-follow-the-configured-mac-slot-for-a-row-frame (cdr pins) next common (1+ age))))))

(local (defthmd s03-a-released-mac-slot-prefix-preserves-every-other-physical-row
  (implies (and (s03-released-tied-logit-observations-p (s03-head-work-observations pins prior common) age row col)
                (unsigned-byte-p 9 probe) (not (equal probe row)))
    (equal (s03-physical-logit-row probe (s03-service-state-after-pins pins prior common))
           (s03-physical-logit-row probe prior)))
  :hints (("Goal"
           :induct (s03-follow-the-configured-mac-slot-for-a-row-frame pins prior common age)
           :in-theory (e/d (s03-head-work-observations s03-service-state-after-pins
                            s03-the-row-frame-work-observer-and-configured-edge-use-the-same-successor)
                           (s03-work-edge s03-source-edge-environment s03-physical-logit-row
                            s03-configured-source-edge s03-released-head-state-p)))
          ("Subgoal *1/2"
           :use ((:instance stories260k-fit03-a-configured-head-clock-frames-normalization-and-all-unwritten-logit-rows
                            (pins (car pins)) (pc 99) (column col) (norm-col 0)))
           :in-theory (e/d (s03-released-tied-logit-clock-p s03-head-work-observations
                            s03-service-state-after-pins s03-released-tied-logit-observations-p
                            s03-the-row-frame-work-observer-and-configured-edge-use-the-same-successor)
                           (s03-work-edge s03-source-edge-environment s03-configured-source-edge
                            s03-physical-logit-row s03-released-head-state-p
                            unsigned-byte-p integer-range-p))))))

(defthm stories260k-fit03-a-released-physical-logit-row-evaluation-preserves-every-other-logit-word
  (b* (((mv last & released) (s03-run-configured-tied-logit-row slots prior row col)))
    (implies (and released (unsigned-byte-p 9 probe) (not (equal probe row)))
      (equal (s03-physical-logit-row probe last)
             (s03-physical-logit-row probe prior))))
  :hints (("Goal" :induct (s03-run-configured-tied-logit-row slots prior row col)
           :in-theory (e/d (s03-run-configured-tied-logit-row)
                           (s03-physical-logit-row s03-service-state-after-pins s03-head-work-observations
                            s03-released-tied-logit-observations-p s260-source-configuration
                            s260-trained-rom-words s03-physical-final-normalization-word)))
          ("Subgoal *1/2"
           :use ((:instance s03-a-released-mac-slot-prefix-preserves-every-other-physical-row
                            (age 0) (pins (car slots)) (common (s260-source-configuration))))))
  :rule-classes nil)
