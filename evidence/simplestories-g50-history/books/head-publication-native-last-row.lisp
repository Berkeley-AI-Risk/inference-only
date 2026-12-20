(in-package "SV")

(include-book "head-publication-native-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/last" :dir :system))

(defun fq468-head-last-admission-ordinal (n k argmax outs)
  (if (zp n)
      nil
    (let ((ordinal (1- n)))
      (if (fq468-head-row-take argmax (+ k (* 2 ordinal)) outs)
          ordinal
        (fq468-head-last-admission-ordinal ordinal k argmax outs)))))

(defthm fq468-head-last-admission-is-the-last-row-of-the-observed-transcript
  (let* ((rows (fq468-head-argmax-observed-rows n k argmax outs))
         (ordinal (fq468-head-last-admission-ordinal n k argmax outs))
         (clock (+ k (* 2 ordinal))))
    (implies (and (natp n) (natp k) (consp rows))
             (and (natp ordinal) (< ordinal n)
                  (fq468-head-row-take argmax clock outs)
                  (equal (fq468-head-offered-row argmax clock outs) (car (last rows))))))
  :hints (("Goal" :induct (fq468-head-last-admission-ordinal n k argmax outs)
           :in-theory (disable fq468-head-row-take fq468-head-offered-row)))
  :rule-classes nil)

(local
 (defthm fq468-head-last-row-of-a-nonempty-transcript-is-at-length-minus-one
   (implies (consp rows)
            (equal (car (last rows)) (nth (1- (len rows)) rows)))
   :hints (("Goal" :induct (last rows) :in-theory (enable last)))))

(local
 (defthm fq468-head-last-vocabulary-row-has-id-4018
   (let ((rows (fq468-head-model-logits xs input-exp image)))
     (implies (and (signed-byte-p 8 input-exp) (<= -101 input-exp)
                   (fq468-head-image-has-pinned-tied-regions image))
              (and (consp rows) (equal (hc-tuple-id (car (last rows))) 4018))))
   :hints (("Goal"
            :use (fq468-head-model-has-exactly-4019-rows
                  (:instance fq468-head-model-logit-is-in-order-at-every-vocabulary-index (rank 4018)))
            :in-theory (e/d (hc-in-order-row)
                            (fq468-head-model-logits fq468-head-image-has-pinned-tied-regions
                             hc-exponent-qualifies signed-byte-p nth last))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-head-selector-window-qualifies-each-sampled-ordinal
  (let ((clock (+ k (* 2 ordinal))))
    (implies (and (natp n) (natp k) (natp ordinal) (< ordinal n)
                  (fq468-g50-head-selector-samples n k envs outs))
             (fq468-g50-head-selector-sample clock envs outs)))
  :hints (("Goal" :induct (fq468-g50-head-selector-samples n k envs outs)
           :in-theory (disable fq468-g50-head-selector-sample)))
  :rule-classes nil)

(defthm fq468-g50-head-completed-transcript-determines-the-final-accepted-row-clock
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (argmax (fq468-g50-head-argmax-clock-view))
         (ordinal (fq468-head-last-admission-ordinal n k argmax outs))
         (clock (+ k (* 2 ordinal))))
    (implies (and (fq468-head-model-selector-scan n k xs input-exp image argmax outs)
                  (fq468-g50-head-selector-samples n k envs outs))
             (and (natp ordinal) (< ordinal n)
                  (fq468-g50-head-selector-sample clock envs outs)
                  (fq468-head-row-take argmax clock outs)
                  (equal (hc-tuple-id (fq468-head-offered-row argmax clock outs)) 4018))))
  :hints (("Goal"
           :use (fq468-head-last-vocabulary-row-has-id-4018
                 (:instance fq468-head-last-admission-is-the-last-row-of-the-observed-transcript
                            (argmax (fq468-g50-head-argmax-clock-view))
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-g50-head-selector-window-qualifies-each-sampled-ordinal
                            (ordinal (fq468-head-last-admission-ordinal n k (fq468-g50-head-argmax-clock-view)
                                       (fsm-eval envs initst (g50-candidate-board-fsm))))
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm)))))
           :in-theory (e/d (fq468-head-model-selector-scan)
                           (fsm-eval g50-candidate-board-fsm fq468-head-last-admission-ordinal
                            fq468-head-selector-window fq468-head-argmax-observed-rows
                            fq468-head-model-logits fq468-g50-head-selector-samples
                            fq468-g50-head-selector-sample fq468-head-offered-row fq468-head-row-take))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq468-head-native-scan-admission-matches-the-route-view
   (let ((clock (fq468-g50-head-argmax-clock-view))
         (route (fq468-g50-head-argmax-input-view)))
     (and (equal (fq468-head-row-take clock k outs) (fq468-head-row-take route k outs))
          (equal (hc-tuple-id (fq468-head-offered-row clock k outs))
                 (hc-tuple-id (fq468-head-offered-row route k outs)))))
   :hints (("Goal" :in-theory (e/d (fq468-g50-head-argmax-clock-view fq468-g50-head-argmax-input-view
                                   fq468-head-row-take fq468-head-offered-row fq468-projection-tile-pin)
                                  (lhs-eval-zx))))
   :rule-classes nil))

(local
 (defthm fq468-head-routed-final-admission-requires-scan-and-qualifies-the-tail
   (implies (and (fq468-head-result-route-clock wrapper datapath shell argmax k outs)
                 (fq468-head-row-take argmax k outs)
                 (equal (hc-tuple-id (fq468-head-offered-row argmax k outs)) 4018))
            (and (equal (fq468-projection-tile-pin 'phase shell k outs) 20)
                 (implies (equal (fq468-projection-tile-pin 'fault shell k outs) 0)
                          (equal (fq468-projection-tile-pin 'head-last-transfer shell k outs) 1))))
   :hints (("Goal" :in-theory (enable fq468-head-result-route-clock fq468-head-offered-row
                                     fq468-head-row-take)
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-head-live-result-qualification-closes-the-shell-fault
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (shell (fq468-g50-head-shell-view)))
     (implies (and (fq468-g50-head-shell-live-clock k envs outs)
                   (fq468-g50-head-route-environment k envs outs)
                   (fq468-g50-head-route-known-clock k outs)
                   (equal (fq468-projection-tile-pin 'phase shell k outs) 20))
              (equal (fq468-projection-tile-pin 'fault shell k outs) 0)))
   :hints (("Goal"
            :use ((:instance fq468-g50-head-shell-qualifies-ready-with-scan-and-faults (base-cycle k)))
            :in-theory (e/d (fq468-g50-head-shell-live-clock fq468-g50-head-route-environment
                             fq468-g50-head-route-known-clock fq468-g50-head-shell-view
                             fq468-projection-tile-pin)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx unsigned-byte-p
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                             fq468-g50-head-shell-clock-environment))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-head-result-and-publication-observe-the-same-shell-phase
   (equal (fq468-projection-tile-pin 'phase (fq468-g50-head-shell-view) k outs)
          (fq468-projection-tile-pin 'phase (fq468-g50-head-publication-view) k outs))
   :hints (("Goal" :in-theory (e/d (fq468-g50-head-shell-view fq468-g50-head-publication-view
                                   fq468-projection-tile-pin)
                                  (lhs-eval-zx))))
   :rule-classes nil))

(defthm fq468-g50-head-live-final-selector-admission-is-the-shell-last-transfer
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (argmax (fq468-g50-head-argmax-clock-view))
         (shell (fq468-g50-head-shell-view))
         (publication (fq468-g50-head-publication-view)))
    (implies (and (fq468-g50-head-selector-sample k envs outs)
                  (fq468-g50-head-shell-live-clock k envs outs)
                  (fq468-head-row-take argmax k outs)
                  (equal (hc-tuple-id (fq468-head-offered-row argmax k outs)) 4018))
             (and (equal (fq468-projection-tile-pin 'phase publication k outs) 20)
                  (equal (fq468-projection-tile-pin 'head-last-transfer shell k outs) 1))))
  :hints (("Goal"
           :use (fq468-g50-head-projection-routes-to-the-physical-argmax-on-the-same-clock
                 fq468-head-live-result-qualification-closes-the-shell-fault
                 (:instance fq468-head-native-scan-admission-matches-the-route-view
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-head-result-and-publication-observe-the-same-shell-phase
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-head-routed-final-admission-requires-scan-and-qualifies-the-tail
                            (wrapper (fq468-g50-head-wrapper-view)) (datapath (fq468-g50-head-datapath-view))
                            (shell (fq468-g50-head-shell-view)) (argmax (fq468-g50-head-argmax-input-view))
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm)))))
           :in-theory (e/d (fq468-g50-head-selector-sample)
                           (fsm-eval g50-candidate-board-fsm fq468-g50-head-selector-environment
                            fq468-g50-head-selector-live-sample fq468-g50-head-selector-known-sample
                            fq468-g50-head-shell-live-clock fq468-g50-head-route-environment
                            fq468-g50-head-route-known-clock fq468-head-result-route-clock
                            fq468-head-offered-row fq468-head-row-take))
           :do-not-induct t))
  :rule-classes nil)
