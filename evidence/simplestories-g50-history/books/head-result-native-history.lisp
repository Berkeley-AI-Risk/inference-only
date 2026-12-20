(in-package "SV")

(include-book "head-result-native-route" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-g50-head-group-result-sample (group k engine envs outs)
  (let ((wrapper (fq468-g50-head-wrapper-view))
        (datapath (fq468-g50-head-datapath-view))
        (shell (fq468-g50-head-shell-view)))
    (and (fq468-g50-head-route-environment k envs outs)
         (equal (fq468-projection-tile-pin 'phase datapath k outs) 8)
         (fq468-g50-head-route-known-clock k outs)
         (equal (fq468-projection-tile-pin 'fault shell k outs) 0)
         (implies (fq468-projection-wrapper-takes-result wrapper k outs)
                  (and (natp group)
                       (equal (fq468-projection-tile-pin 'row-base engine k outs) (* 64 group)))))))

(defun fq468-g50-head-group-result-samples (n k group engine envs outs)
  (if (zp n)
      t
    (and (fq468-g50-head-group-result-samples (1- n) k group engine envs outs)
         (fq468-g50-head-group-result-sample group (+ k (* 2 (1- n))) engine envs outs))))

(local
 (defthm fq468-g50-head-group-result-sample-establishes-the-route-clock
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (wrapper (fq468-g50-head-wrapper-view))
          (datapath (fq468-g50-head-datapath-view))
          (shell (fq468-g50-head-shell-view))
          (argmax (fq468-g50-head-argmax-input-view)))
     (implies (fq468-g50-head-group-result-sample group k engine envs outs)
              (and (fq468-head-result-route-clock wrapper datapath shell argmax k outs)
                   (equal (fq468-projection-tile-pin 'fault shell k outs) 0)
                   (implies (fq468-projection-wrapper-takes-result wrapper k outs)
                            (and (natp group)
                                 (equal (fq468-projection-tile-pin 'row-base engine k outs) (* 64 group))
                                 (unsigned-byte-p 13 (fq468-projection-tile-pin 'result-row wrapper k outs))
                                 (unsigned-byte-p 50 (fq468-projection-tile-pin 'result-raw wrapper k outs))
                                 (unsigned-byte-p 8 (fq468-projection-tile-pin 'result-exponent wrapper k outs)))))))
   :hints (("Goal" :use (fq468-g50-head-projection-routes-to-the-physical-argmax-on-the-same-clock)
            :in-theory (e/d (fq468-g50-head-group-result-sample fq468-g50-head-route-known-clock)
                             (fsm-eval g50-candidate-board-fsm fq468-head-result-route-clock
                              fq468-projection-wrapper-takes-result unsigned-byte-p))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-head-group-result-samples-establish-the-route-window
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
    (implies (fq468-g50-head-group-result-samples n k group engine envs outs)
             (fq468-head-group-route-window n k group engine (fq468-g50-head-wrapper-view)
                                            (fq468-g50-head-datapath-view) (fq468-g50-head-shell-view)
                                            (fq468-g50-head-argmax-input-view) outs)))
  :hints (("Goal"
           :induct (fq468-g50-head-group-result-samples n k group engine envs
                                                        (fsm-eval envs initst (g50-candidate-board-fsm)))
           :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-g50-head-group-result-sample
                               fq468-head-result-route-clock fq468-projection-wrapper-takes-result
                               unsigned-byte-p)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-g50-head-group-result-sample-establishes-the-route-clock
                            (k (+ k (* 2 (1- n))))))))
  :rule-classes nil)

(defun fq468-g50-head-result-cut-samples (cuts group k engine envs outs)
  (if (endp cuts)
      t
    (let* ((gap (caar cuts))
           (clocks (cadar cuts))
           (start (+ k (* 2 gap))))
      (and (fq468-g50-head-group-result-samples gap k group engine envs outs)
           (fq468-g50-head-group-result-samples clocks start group engine envs outs)
           (fq468-g50-head-result-cut-samples (cdr cuts) (+ 1 group) (+ start (* 2 clocks))
                                             engine envs outs)))))

(defthm fq468-g50-head-result-cut-samples-establish-the-route-calendar
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
    (implies (fq468-g50-head-result-cut-samples cuts group k engine envs outs)
             (fq468-head-result-route-cuts cuts group k engine (fq468-g50-head-wrapper-view)
                                           (fq468-g50-head-datapath-view) (fq468-g50-head-shell-view)
                                           (fq468-g50-head-argmax-input-view) outs)))
  :hints (("Goal"
           :induct (fq468-g50-head-result-cut-samples cuts group k engine envs
                                                      (fsm-eval envs initst (g50-candidate-board-fsm)))
           :in-theory (disable fsm-eval g50-candidate-board-fsm
                               fq468-g50-head-group-result-samples fq468-head-group-route-window))
          ("Subgoal *1/2"
           :use ((:instance fq468-g50-head-group-result-samples-establish-the-route-window (n (caar cuts)))
                 (:instance fq468-g50-head-group-result-samples-establish-the-route-window
                            (n (cadar cuts)) (k (+ k (* 2 (caar cuts))))))))
  :rule-classes nil)

(defthm fq468-g50-head-completed-projection-delivers-all-4019-model-scores-to-argmax
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (argmax (fq468-g50-head-argmax-input-view))
         (rows (fq468-head-argmax-observed-rows (fq468-head-cut-clocks cuts) k argmax outs)))
    (implies (and (fq468-g50-head-result-cut-samples cuts 0 k engine envs outs)
                  (fq468-head-completed-group-cuts cuts 0 k xs input-exp image engine tiles
                                                   (fq468-g50-head-wrapper-view) outs))
             (and (equal rows (fq468-head-model-logits xs input-exp image))
                  (equal (len rows) 4019))))
  :hints (("Goal"
           :use ((:instance fq468-g50-head-result-cut-samples-establish-the-route-calendar (group 0))
                 (:instance fq468-head-argmax-accepts-all-4019-model-logits-in-order
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm)))
                            (argmax (fq468-g50-head-argmax-input-view))
                            (wrapper (fq468-g50-head-wrapper-view))
                            (datapath (fq468-g50-head-datapath-view))
                            (shell (fq468-g50-head-shell-view))))
           :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-g50-head-result-cut-samples
                               fq468-head-result-route-cuts fq468-head-completed-group-cuts
                               fq468-head-argmax-observed-rows)
           :do-not-induct t))
  :rule-classes nil)
