(in-package "SV")

(include-book "terminal-final-rms-vector-ram-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-tile-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-g50-final-rms-vector-cell (row k outs)
  (4vec-part-select (* 16 (- 255 row)) 16
                    (fq468-projection-tile-pin 'memory-seen (fq468-final-rms-vector-ram-fsm-output-map) k outs)))

(defund fq468-g50-final-rms-input-live (k envs outs)
  (let ((edge (fq468-final-rms-input-edge-fsm-output-map)))
    (and (natp k) (<= (+ k 3) (len envs))
         (lhprobe-constraintlist-overridemux-eval (fq468-final-rms-input-edge-fsm-constraints)
                                                 (nthcdr k envs) (nthcdr k outs))
         (lhprobe-constraintlist-overridemux-eval (fq468-final-rms-vector-ram-fsm-constraints)
                                                 (nthcdr k envs) (nthcdr k outs))
         (svex-envlists-ovtestsimilar (take 3 (nthcdr k envs)) '(nil nil nil))
         (equal (fq468-projection-tile-pin 'rl-seen edge k outs) 1)
         (equal (fq468-projection-tile-pin 'rr-seen edge (+ 1 k) outs) 1)
         (equal (fq468-projection-tile-pin 'ra-seen edge (+ 2 k) outs) 1)
         (equal (fq468-projection-tile-pin 'lock-seen edge k outs) 1)
         (equal (fq468-projection-tile-pin 'clear-seen edge k outs) 0)
         (equal (fq468-projection-tile-pin 'fail-seen edge k outs) 0)
         (equal (fq468-projection-tile-pin 'up-seen edge k outs) 0)
         (equal (fq468-projection-tile-pin 'cf-seen edge k outs) 0)
         (equal (fq468-projection-tile-pin 'lf-seen edge k outs) 0)
         (equal (fq468-projection-tile-pin 'wd-seen edge k outs) 0)
         (equal (fq468-projection-tile-pin 'pub-seen edge k outs) 0)
         (equal (fq468-projection-tile-pin 'priv-seen edge k outs) 0)
         (equal (fq468-projection-tile-pin 'fault-seen edge k outs) 0)
         (equal (fq468-projection-tile-pin 'nf-seen edge k outs) 0)
         (equal (fq468-projection-tile-pin 'nr-seen edge k outs) 0)
         (equal (fq468-projection-tile-pin 'nd-seen edge k outs) 0)
         (equal (fq468-projection-tile-pin 'root-seen edge k outs) 0)
         (equal (fq468-projection-tile-pin 'div-seen edge k outs) 0))))

(local
 (defthm fq468-final-rms-vector-observes-the-shell-input-bus
   (let ((edge (fq468-final-rms-input-edge-fsm-output-map))
         (ram (fq468-final-rms-vector-ram-fsm-output-map)))
     (and (equal (fq468-projection-tile-pin 'row-seen ram k outs)
                 (fq468-projection-tile-pin 'srow-seen edge k outs))
          (equal (fq468-projection-tile-pin 'word-seen ram k outs)
                 (fq468-projection-tile-pin 'word-seen edge k outs))
          (equal (fq468-projection-tile-pin 'write-seen ram k outs)
                 (fq468-projection-tile-pin 'write edge k outs))
          (equal (fq468-projection-tile-pin 'next-memory ram (+ 2 k) outs)
                 (fq468-projection-tile-pin 'memory-seen ram (+ 2 k) outs))))
   :hints (("Goal" :in-theory (e/d (fq468-projection-tile-pin) (lhs-eval-zx nth))))
   :rule-classes nil))

(defthm fq468-g50-final-rms-send-installs-the-registered-layer-five-word
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (edge (fq468-final-rms-input-edge-fsm-output-map))
         (row (fq468-projection-tile-pin 'srow-seen edge k outs))
         (word (fq468-projection-tile-pin 'word-seen edge k outs))
         (elapsed (fq468-projection-tile-pin 'elapsed-seen edge k outs)))
    (implies (and (fq468-g50-final-rms-input-live k envs outs)
                  (equal (fq468-projection-tile-pin 'shell-seen edge k outs) 13)
                  (equal (fq468-projection-tile-pin 'phase-seen edge k outs) 1)
                  (equal (fq468-projection-tile-pin 'row-seen edge k outs) row)
                  (unsigned-byte-p 8 row) (unsigned-byte-p 16 word) (not (equal word 32768))
                  (unsigned-byte-p 32 elapsed) (< elapsed 1999999))
             (equal (fq468-g50-final-rms-vector-cell row (+ 2 k) outs) word)))
  :hints (("Goal"
           :use ((:instance fq468-g50-final-rms-send-writes-the-selected-layer-five-word
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-g50-final-rms-vector-captures-the-physical-input-word
                            (base-cycle k) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-final-rms-vector-observes-the-shell-input-bus
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm)))))
           :in-theory (e/d (fq468-g50-final-rms-input-live fq468-g50-final-rms-vector-cell
                            fq468-projection-tile-pin)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            4vec-part-select fix lhprobe-constraintlist-overridemux-eval
                            svex-envlists-ovtestsimilar unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)
