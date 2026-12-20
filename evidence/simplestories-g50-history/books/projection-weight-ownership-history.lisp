(in-package "SV")

(include-book "projection-weight-ownership-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-activation-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-projection-weight-owner-pin (name k outs)
  (fq468-frame-buffer-pin (fq468-projection-weight-owner-fsm-output-map) name k outs))

(defund fq468-projection-weight-owner-at (k outs)
  (fq468-projection-weight-ownership
   (fq468-projection-weight-owner-pin 'pp-seen k outs)
   (fq468-projection-weight-owner-pin 'sp-seen k outs)
   (fq468-projection-weight-owner-pin 'ds-seen k outs)))

(defund fq468-projection-weight-owner-clock (k reset envs outs)
  (and (fq468-clock (fq468-projection-weight-owner-fsm-constraints) k envs outs)
       (equal (fq468-projection-weight-owner-pin 'rl-seen k outs) reset)
       (equal (fq468-projection-weight-owner-pin 'rr-seen (+ 1 k) outs) reset)
       (equal (fq468-projection-weight-owner-pin 'ra-seen (+ 2 k) outs) reset)))

(defun fq468-projection-weight-owner-ports-defined (fields k outs)
  (if (endp fields)
      t
    (and (unsigned-byte-p (cdar fields) (fq468-projection-weight-owner-pin (caar fields) k outs))
         (fq468-projection-weight-owner-ports-defined (cdr fields) k outs))))

(defund fq468-projection-weight-owner-live-clock (k envs outs)
  (and (fq468-projection-weight-owner-clock k 1 envs outs)
       (fq468-projection-weight-owner-ports-defined
        '((pp-seen . 3) (ds-seen . 1) (sp-seen . 3)
          (clear-seen . 1) (lock-seen . 1) (up-seen . 1) (pf-seen . 1)
          (sf-seen . 1) (mf-seen . 1) (ef-seen . 1) (eb-seen . 1)
          (ed-seen . 1) (es-seen . 1) (start-seen . 1) (desc-seen . 1)
          (act-seen . 1) (last-seen . 1) (ae-seen . 1) (we-seen . 1)
          (re-seen . 1) (ge-seen . 1) (group-seen . 6) (groups-seen . 7)
          (dr-seen . 1) (rsp-seen . 1) (rf-seen . 1) (owner-seen . 2)
          (ow-seen . 12) (wr-seen . 1) (drain-seen . 1) (mb-seen . 1)
          (accepted-seen . 10) (gb-seen . 10) (issued-seen . 11)
          (consumed-seen . 11) (gw-seen . 11) (pair-seen . 1)
          (sdv-seen . 1) (bb-seen . 18) (wb-seen . 21) (oj-seen . 4) (cols-seen . 10)
          (mr-seen . 1) (mt-seen . 1) (md-seen . 1) (count-seen . 7) (lanes-seen . 7)
          (sg-seen . 6) (row-seen . 13) (ml-seen . 1) (mult-seen . 16)
          (ht-seen . 1) (wa-seen . 1) (wl-seen . 1))
        k outs)))

(local (defthm fq468-projection-weight-owner-next-state-observers
  (and (equal (fq468-projection-weight-owner-pin 'next-parent k outs)
              (fq468-projection-weight-owner-pin 'pp-seen k outs))
       (equal (fq468-projection-weight-owner-pin 'next-reader k outs)
              (fq468-projection-weight-owner-pin 'sp-seen k outs))
       (equal (fq468-projection-weight-owner-pin 'next-done-seen k outs)
              (fq468-projection-weight-owner-pin 'ds-seen k outs)))
  :hints (("Goal" :in-theory (e/d (fq468-projection-weight-owner-pin fq468-frame-buffer-pin)
                                 (nth lhs-eval-zx))))))

(local (defthm fq468-projection-weight-owner-reset-clock-establishes-the-invariant
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-projection-weight-owner-clock k 0 envs outs)
             (fq468-projection-weight-owner-at (+ 2 k) outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-projection-reset-establishes-weight-ownership
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-projection-weight-owner-clock fq468-projection-weight-owner-at
                            fq468-projection-weight-ownership fq468-projection-weight-owner-pin
                            fq468-clock fq468-frame-buffer-pin fq468-outputs)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-weight-owner-live-clock-preserves-the-invariant
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-projection-weight-owner-live-clock k envs outs)
                  (fq468-projection-weight-owner-at k outs))
             (fq468-projection-weight-owner-at (+ 2 k) outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-projection-clock-preserves-weight-ownership
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-projection-weight-owner-clock fq468-projection-weight-owner-at
                            fq468-projection-weight-owner-live-clock fq468-projection-weight-owner-ports-defined
                            fq468-projection-weight-owner-pin fq468-frame-buffer-pin fq468-clock fq468-outputs)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take unsigned-byte-p
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not '(generalize eliminate-destructors)
           :do-not-induct t))
  :rule-classes nil))

(defun fq468-projection-weight-owner-window (n k envs outs)
  (if (zp n)
      t
    (and (or (fq468-projection-weight-owner-clock k 0 envs outs)
             (fq468-projection-weight-owner-live-clock k envs outs))
         (fq468-projection-weight-owner-window (1- n) (+ 2 k) envs outs))))

(defthm fq468-g50-projection-weight-ownership-holds-through-a-physical-window
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-projection-weight-owner-window n k envs outs)
                  (fq468-projection-weight-owner-at k outs))
             (fq468-projection-weight-owner-at (fq468-after-clocks n k) outs)))
  :hints (("Goal" :induct (fq468-projection-weight-owner-window n k envs (fq468-outputs envs initst))
                  :in-theory (enable fq468-after-clocks)
                  :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use (fq468-projection-weight-owner-reset-clock-establishes-the-invariant
                                 fq468-projection-weight-owner-live-clock-preserves-the-invariant)))
  :rule-classes nil)

(defthm fq468-g50-projection-reset-and-physical-window-establish-weight-ownership
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-projection-weight-owner-clock reset 0 envs outs)
                  (fq468-projection-weight-owner-window n (+ 2 reset) envs outs))
             (fq468-projection-weight-owner-at (fq468-after-clocks n (+ 2 reset)) outs)))
  :hints (("Goal"
           :use ((:instance fq468-projection-weight-owner-reset-clock-establishes-the-invariant (k reset))
                 (:instance fq468-g50-projection-weight-ownership-holds-through-a-physical-window
                   (k (+ 2 reset))))
           :in-theory (disable fq468-projection-weight-owner-window fq468-after-clocks)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-projection-load-with-weight-ownership-cannot-accept-weight
  (let ((outs (fq468-outputs envs initst))
        (map (fq468-projection-activation-ports-fsm-output-map)))
    (implies (and (fq468-clock (fq468-projection-weight-owner-fsm-constraints) k envs outs)
                  (fq468-projection-weight-owner-at k outs)
                  (equal (fq468-projection-weight-owner-pin 'pp-seen k outs) 1))
             (equal (fq468-frame-buffer-pin map 'weight-take k outs) 0)))
  :hints (("Goal"
           :use ((:instance fq468-g50-projection-quiescent-reader-cannot-transfer-weight (base-cycle k)))
           :in-theory (e/d (fq468-projection-weight-owner-at fq468-projection-weight-ownership
                            fq468-projection-weight-owner-pin fq468-frame-buffer-pin fq468-clock fq468-outputs)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)
