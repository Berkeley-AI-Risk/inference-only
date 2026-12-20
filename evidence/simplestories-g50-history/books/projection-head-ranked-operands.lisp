(in-package "SV")

(include-book "projection-ranked-operands" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-head-prefetch-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-g50-head-ranked-parent-view ()
  (cons (cons 'phase (cdr (hons-get 'phase-seen (fq468-head-group-activation-clock-fsm-output-map))))
        (fq468-projection-activation-ports-fsm-output-map)))

(local
 (defthm fq468-head-rank-view-keeps-the-physical-activation-and-weight-pins
   (implies (not (equal pin 'phase))
            (equal (fq468-frame-buffer-pin (fq468-g50-head-ranked-parent-view) pin k outs)
                   (fq468-frame-buffer-pin (fq468-projection-activation-ports-fsm-output-map) pin k outs)))
   :hints (("Goal" :in-theory (e/d (fq468-g50-head-ranked-parent-view fq468-frame-buffer-pin)
                                  (lhs-eval-zx nth))))))

(local
 (defthm fq468-head-rank-view-preserves-the-observed-admission-calendar
   (equal (fq468-projection-activation-admissions n (fq468-g50-head-ranked-parent-view) k age outs)
          (fq468-projection-activation-admissions n (fq468-projection-activation-ports-fsm-output-map)
                                                  k age outs))
   :hints (("Goal"
            :induct (fq468-projection-activation-admissions n (fq468-g50-head-ranked-parent-view) k age outs)
            :in-theory (e/d (fq468-projection-activation-admissions)
                            (fq468-frame-buffer-pin fq468-g50-head-ranked-parent-view
                             (:e fq468-g50-head-ranked-parent-view)
                             (:e fq468-projection-activation-ports-fsm-output-map)))
            :do-not '(generalize eliminate-destructors)))))

(local
 (defthm fq468-head-rank-view-preserves-the-model-activation-observations
   (equal (fq468-projection-admissions-use-model-words records epoch
                                                      (fq468-g50-head-ranked-parent-view) frame outs)
          (fq468-projection-admissions-use-model-words records epoch
                                                      (fq468-projection-activation-ports-fsm-output-map)
                                                      frame outs))
   :hints (("Goal"
            :induct (fq468-projection-admissions-use-model-words records epoch
                                                               (fq468-g50-head-ranked-parent-view) frame outs)
            :in-theory (e/d (fq468-projection-admissions-use-model-words)
                            (fq468-frame-buffer-pin fq468-g50-head-ranked-parent-view fq468-after-clocks
                             (:e fq468-g50-head-ranked-parent-view)
                             (:e fq468-projection-activation-ports-fsm-output-map) nth loghead))
            :do-not '(generalize eliminate-destructors)))))

(local
 (defthm fq468-head-rank-view-preserves-the-model-weight-observations
   (equal (fq468-projection-group-matches-stripes records column group packed epoch
                                                  (fq468-g50-head-ranked-parent-view) outs)
          (fq468-projection-group-matches-stripes records column group packed epoch
                                                  (fq468-projection-activation-ports-fsm-output-map) outs))
   :hints (("Goal"
            :induct (fq468-projection-group-matches-stripes records column group packed epoch
                                                           (fq468-g50-head-ranked-parent-view) outs)
            :in-theory (e/d (fq468-projection-group-matches-stripes)
                            (fq468-frame-buffer-pin fq468-g50-head-ranked-parent-view fq468-after-clocks
                             (:e fq468-g50-head-ranked-parent-view)
                             (:e fq468-projection-activation-ports-fsm-output-map) acl2::ssv-stripe))
            :do-not '(generalize eliminate-destructors)))))

(defthm fq468-g50-head-prefetch-and-model-weights-supply-the-ranked-arithmetic-operands
  (let* ((ports (fq468-projection-activation-ports-fsm-output-map))
         (parent (fq468-g50-head-ranked-parent-view))
         (outs (fq468-outputs envs initst))
         (stripes (acl2::ssv-stripes-from packed 0))
         (records (fq468-projection-activation-admissions n ports k 0 outs)))
    (implies (and (natp n) (natp prefix) (<= prefix n) (natp k)
                  (equal (len frame) 256) (fq468-projection-a16-list-p frame)
                  (equal (len stripes) 256)
                  (fq468-g50-head-prefetch-window n k envs outs)
                  (fq468-g50-head-frame-in-projection-ram 256 k frame outs)
                  (fq468-g50-head-latch-has-its-column k frame outs)
                  (fq468-projection-columns-have-rank 0 256 parent adapter engine k outs)
                  (fq468-projection-column-window n k parent adapter engine tile outs)
                  (fq468-projection-group-matches-stripes records 0 group packed k ports outs))
             (fq468-projection-parent-operand-window prefix k parent frame stripes outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-head-prefetch-window-supplies-every-admitted-activation
                            (age 0) (epoch k) (values frame))
                 (:instance fq468-projection-observed-calendar-supplies-the-ranked-operand-window
                            (map (fq468-g50-head-ranked-parent-view)) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-after-clocks)
                           (fq468-outputs fsm-eval g50-candidate-board-fsm fq468-frame-buffer-pin
                            fq468-g50-head-ranked-parent-view fq468-projection-activation-admissions
                            (:e fq468-g50-head-ranked-parent-view)
                            (:e fq468-projection-activation-ports-fsm-output-map)
                            fq468-g50-head-prefetch-window fq468-g50-head-frame-in-projection-ram
                            fq468-g50-head-latch-has-its-column fq468-projection-a16-list-p
                            fq468-projection-columns-have-rank fq468-projection-column-window
                            fq468-projection-group-matches-stripes fq468-projection-parent-operand-window
                            acl2::ssv-stripes-from))
           :do-not-induct t))
  :rule-classes nil)
