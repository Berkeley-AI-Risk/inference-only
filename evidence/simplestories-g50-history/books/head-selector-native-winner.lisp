(in-package "SV")

(include-book "head-selector-native-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-selector-winner" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-head-transcript-spans-share-transfers (n m k argmax outs)
  (if (<= n m)
      (not (fq468-head-argmax-observed-rows (- m n) (+ k (* 2 n)) argmax outs))
    (not (fq468-head-argmax-observed-rows (- n m) (+ k (* 2 m)) argmax outs))))

(local
 (defthm fq468-head-transcript-spans-with-a-quiet-tail-agree
   (implies (and (natp n) (natp m) (natp k)
                 (fq468-head-transcript-spans-share-transfers n m k argmax outs))
            (equal (fq468-head-argmax-observed-rows n k argmax outs)
                   (fq468-head-argmax-observed-rows m k argmax outs)))
   :hints (("Goal"
            :use ((:instance fq468-head-argmax-observed-rows-split (left n) (right (- m n)))
                  (:instance fq468-head-argmax-observed-rows-split (left m) (right (- n m))))
            :in-theory (e/d (fq468-head-transcript-spans-share-transfers)
                             (fq468-head-argmax-observed-rows))
            :do-not-induct t))
   :rule-classes nil))

(defun fq468-g50-head-selector-samples (n k envs outs)
  (if (zp n)
      t
    (and (fq468-g50-head-selector-samples (1- n) k envs outs)
         (fq468-g50-head-selector-sample (+ k (* 2 (1- n))) envs outs))))

(defthm fq468-g50-head-selector-samples-establish-the-physical-window
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
    (implies (fq468-g50-head-selector-samples n k envs outs)
             (fq468-head-selector-window n k (fq468-g50-head-argmax-clock-view) outs)))
  :hints (("Goal" :induct (fq468-g50-head-selector-samples n k envs
                                                          (fsm-eval envs initst (g50-candidate-board-fsm)))
           :in-theory (disable fq468-g50-head-selector-sample fq468-head-selector-clock
                               fsm-eval g50-candidate-board-fsm))
          ("Subgoal *1/2" :use ((:instance fq468-g50-head-selector-sample-establishes-the-rows-or-compare-clock
                                          (k (+ k (* 2 (1- n))))))))
  :rule-classes nil)

(defthm fq468-g50-head-completed-projection-establishes-the-model-selector-scan
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (argmax (fq468-g50-head-argmax-clock-view)))
    (implies (and (natp n) (natp k)
                  (equal (fq468-projection-tile-pin 'phase argmax k outs) 1)
                  (equal (fq468-projection-tile-pin 'expected-row argmax k outs) 0)
                  (not (fq468-head-best-row argmax k outs))
                  (fq468-g50-head-selector-samples n k envs outs)
                  (fq468-g50-head-result-cut-samples cuts 0 k engine envs outs)
                  (fq468-head-completed-group-cuts cuts 0 k xs input-exp image engine tiles
                                                   (fq468-g50-head-wrapper-view) outs)
                  (fq468-head-transcript-spans-share-transfers n (fq468-head-cut-clocks cuts) k argmax outs)
                  (signed-byte-p 8 input-exp) (<= -101 input-exp)
                  (fq468-head-image-has-pinned-tied-regions image))
             (fq468-head-model-selector-scan n k xs input-exp image argmax outs)))
  :hints (("Goal"
           :use (fq468-g50-head-selector-clock-view-accepts-the-model-transcript
                 fq468-g50-head-selector-samples-establish-the-physical-window
                 (:instance fq468-head-transcript-spans-with-a-quiet-tail-agree
                            (argmax (fq468-g50-head-argmax-clock-view))
                            (m (fq468-head-cut-clocks cuts))
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm)))))
           :in-theory (e/d (fq468-head-model-selector-scan)
                            (fsm-eval g50-candidate-board-fsm fq468-head-argmax-observed-rows
                             fq468-g50-head-result-cut-samples fq468-g50-head-selector-samples
                             fq468-head-completed-group-cuts fq468-head-selector-window
                             fq468-head-model-logits fq468-head-cut-clocks
                             fq468-head-transcript-spans-share-transfers))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-g50-head-winner-registers-known (k outs)
  (let ((argmax (fq468-g50-head-argmax-clock-view)))
    (and (unsigned-byte-p 12 (fq468-projection-tile-pin 'best-token argmax k outs))
         (unsigned-byte-p 50 (fq468-projection-tile-pin 'best-scaled argmax k outs))
         (unsigned-byte-p 8 (fq468-projection-tile-pin 'best-exp argmax k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'wr-seen (fq468-head-argmax-clock-fsm-output-map)
                                                        k outs)))))

(defthm fq468-g50-head-retired-model-scan-offers-the-greedy-token
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (argmax (fq468-g50-head-argmax-clock-view))
         (end (+ k (* 2 n)))
         (token (hc-tuple-id (fq468-head-model-winner xs input-exp image))))
    (implies (and (fq468-head-model-selector-scan n k xs input-exp image argmax outs)
                  (not (equal (fq468-projection-tile-pin 'phase argmax end outs) 4))
                  (fq468-g50-head-selector-environment end envs outs)
                  (fq468-g50-head-selector-live-sample end outs)
                  (fq468-g50-head-winner-registers-known end outs))
             (and (natp token) (< token 4019)
                  (equal (fq468-projection-tile-pin 'winner-valid argmax end outs) 1)
                  (equal (fq468-projection-tile-pin 'winner-id argmax end outs) token))))
  :hints (("Goal"
           :use ((:instance fq468-head-retired-model-scan-keeps-the-exact-greedy-winner
                            (argmax (fq468-g50-head-argmax-clock-view))
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm))) (candidate nil))
                 (:instance fq468-head-retired-model-scan-has-a-present-in-range-winner
                            (argmax (fq468-g50-head-argmax-clock-view))
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-g50-head-winner-is-held-until-ready
                            (base-cycle (+ k (* 2 n)))
                            (base-cycle+1 (+ k (* 2 n) 1)) (base-cycle+2 (+ k (* 2 n) 2))))
           :in-theory (e/d (fq468-g50-head-selector-environment fq468-g50-head-selector-live-sample
                            fq468-g50-head-winner-registers-known fq468-g50-head-argmax-clock-view
                            fq468-projection-tile-pin fq468-head-model-selector-scan)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx unsigned-byte-p
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            fq468-head-argmax-clock-fsm-constraints fq468-head-compare-fsm-constraints
                            fq468-head-model-winner fq468-head-selector-window
                            fq468-head-argmax-observed-rows fq468-head-model-logits))
           :do-not-induct t))
  :rule-classes nil)
