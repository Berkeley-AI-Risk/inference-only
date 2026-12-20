(in-package "SV")

(include-book "head-result-native-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-argmax-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-argmax-compare" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund fq468-g50-head-argmax-clock-view ()
  (fq468-head-rename-result-probes
   '((reset-n . rl-seen) (phase . phase-seen) (expected-row . row-seen)
     (best-valid . bv-seen) (best-token . bi-seen) (best-scaled . bs-seen) (best-exp . bx-seen)
     (row-zero-exp . base-seen) (pending-token . pi-seen) (pending-scaled . ps-seen)
     (pending-exp . px-seen) (fault . fault-seen) (clear . clear-seen)
     (locked . lock-seen) (upstream-fault . up-seen)
     (row-valid . valid-seen) (row-ready . row-ready) (row-index . index-seen)
     (row-scaled . score-seen) (row-exp . exp-seen) (row-last . last-seen)
     (row-better . better-seen) (winner-valid . winner-valid) (winner-id . winner-id))
   (fq468-head-argmax-clock-fsm-output-map)))

(defthm fq468-g50-head-argmax-clock-uses-the-routed-row-pins
  (let ((route (fq468-g50-head-argmax-input-view))
        (clock (fq468-g50-head-argmax-clock-view)))
    (and (equal (cadr (hons-get 'row-valid route)) (cadr (hons-get 'row-valid clock)))
         (equal (cadr (hons-get 'row-ready route)) (cadr (hons-get 'row-ready clock)))
         (equal (cadr (hons-get 'row-index route)) (cadr (hons-get 'row-index clock)))
         (equal (cadr (hons-get 'row-scaled route)) (cadr (hons-get 'row-scaled clock)))
         (equal (cadr (hons-get 'row-exp route)) (cadr (hons-get 'row-exp clock)))
         (equal (cadr (hons-get 'row-last route)) (cadr (hons-get 'row-last clock)))))
  :hints (("Goal" :in-theory (enable fq468-g50-head-argmax-clock-view
                                    fq468-g50-head-argmax-input-view)))
  :rule-classes nil)

(defthm fq468-g50-head-comparator-uses-the-pending-and-incumbent-registers-of-the-selector
  (let ((compare (fq468-head-compare-fsm-output-map))
        (clock (fq468-g50-head-argmax-clock-view)))
    (and (equal (cadr (hons-get 'lv-seen compare)) (cadr (hons-get 'pending-scaled clock)))
         (equal (cadr (hons-get 'lx-seen compare)) (cadr (hons-get 'pending-exp clock)))
         (equal (cadr (hons-get 'rv-seen compare)) (cadr (hons-get 'best-scaled clock)))
         (equal (cadr (hons-get 'rx-seen compare)) (cadr (hons-get 'best-exp clock)))
         (equal (cadr (hons-get 'valid-seen compare)) (cadr (hons-get 'best-valid clock)))
         (equal (cadr (hons-get 'better compare)) (cadr (hons-get 'row-better clock)))))
  :hints (("Goal" :in-theory (enable fq468-g50-head-argmax-clock-view)))
  :rule-classes nil)

(local
 (defthm fq468-g50-head-argmax-views-agree-on-each-offered-and-accepted-row
   (let ((clock (fq468-g50-head-argmax-clock-view))
         (route (fq468-g50-head-argmax-input-view)))
     (and (equal (fq468-head-row-take clock k outs) (fq468-head-row-take route k outs))
          (equal (fq468-head-offered-row clock k outs) (fq468-head-offered-row route k outs))))
   :hints (("Goal" :in-theory (enable fq468-head-row-take fq468-head-offered-row
                                     fq468-projection-tile-pin fq468-g50-head-argmax-clock-view
                                     fq468-g50-head-argmax-input-view)))
   :rule-classes nil))

(defthm fq468-g50-head-argmax-views-agree-on-the-complete-transfer-history
  (equal (fq468-head-argmax-observed-rows n k (fq468-g50-head-argmax-clock-view) outs)
         (fq468-head-argmax-observed-rows n k (fq468-g50-head-argmax-input-view) outs))
  :hints (("Goal" :induct (fq468-head-argmax-observed-rows n k (fq468-g50-head-argmax-clock-view) outs)
           :in-theory (disable fq468-head-row-take fq468-head-offered-row))
          ("Subgoal *1/3"
           :use ((:instance fq468-g50-head-argmax-views-agree-on-each-offered-and-accepted-row
                            (k (+ k (* 2 (1- n)))))))
          ("Subgoal *1/2"
           :use ((:instance fq468-g50-head-argmax-views-agree-on-each-offered-and-accepted-row
                            (k (+ k (* 2 (1- n))))))))
  :rule-classes nil)

(defthm fq468-g50-head-selector-clock-view-accepts-the-model-transcript
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (rows (fq468-head-argmax-observed-rows (fq468-head-cut-clocks cuts) k
                                               (fq468-g50-head-argmax-clock-view) outs)))
    (implies (and (fq468-g50-head-result-cut-samples cuts 0 k engine envs outs)
                  (fq468-head-completed-group-cuts cuts 0 k xs input-exp image engine tiles
                                                   (fq468-g50-head-wrapper-view) outs))
             (and (equal rows (fq468-head-model-logits xs input-exp image))
                  (equal (len rows) 4019))))
  :hints (("Goal"
           :use (fq468-g50-head-completed-projection-delivers-all-4019-model-scores-to-argmax
                 (:instance fq468-g50-head-argmax-views-agree-on-the-complete-transfer-history
                            (n (fq468-head-cut-clocks cuts))
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm)))))
           :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-head-argmax-observed-rows
                               fq468-g50-head-result-cut-samples fq468-head-completed-group-cuts)
           :do-not-induct t))
  :rule-classes nil)
