(in-package "SV")

(include-book "terminal-final-rms-modeled-input-calendar" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthm fq468-g50-final-rms-child-control-window-qualifies-the-physical-clocks
  (implies (fq468-final-rms-child-capture-control-window n k envs outs)
           (qfh-physical-window n k envs outs))
  :hints (("Goal"
           :induct (fq468-final-rms-child-capture-control-window n k envs outs)
           :in-theory (e/d (fq468-final-rms-child-capture-controls)
                           (fq468-final-rms-input-schedule-clock qfn-physical-clock
                            qfn-regs-ok-at qfn-signals-ok-at qfn-range-at))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

(local
 (defthm fq468-final-rms-input-capture-clock-cannot-consume-a-result
   (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
     (implies (and (natp k) (< row 256)
                   (fq468-final-rms-child-capture-position row k outs)
                   (fq468-final-rms-child-capture-clock take row k envs outs))
              (equal (qfn-o-resv-at k outs) 0)))
   :hints (("Goal"
            :use qfn-cycle-follows-the-model
            :in-theory (e/d (fq468-final-rms-child-capture-position fq468-final-rms-child-capture-clock
                             qfn-model-state-at acl2::nrm-result-valid)
                            (fsm-eval g50-candidate-board-fsm qfn-physical-clock qfn-regs-ok-at
                             qfn-signals-ok-at qfn-range-at qfn-model-input-at acl2::nrm-live
                             acl2::nrm-cycle acl2::nrm-input-ready acl2::nrm-done-valid
                             acl2::nrm-start-ready acl2::nrm-busy acl2::nrm-state-p acl2::nrm-input-p logext))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-final-rms-ordered-child-inputs-exclude-a-restart-and-result-consumption
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
    (implies (and (natp k)
                  (fq468-final-rms-child-capture-position row k outs)
                  (fq468-final-rms-child-capture-window schedule row k envs outs))
             (fq468-final-rms-normalizer-capture-window (len schedule) k outs)))
  :hints (("Goal"
           :induct (fq468-final-rms-child-capture-window
                    schedule row k envs (fsm-eval envs initst (g50-candidate-board-fsm)))
           :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-final-rms-child-capture-position
                               fq468-final-rms-child-capture-clock)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-final-rms-input-capture-clock-cannot-consume-a-result
                            (take (car schedule)))
                 (:instance fq468-g50-final-rms-child-capture-advances-only-on-its-ordered-input
                            (take (car schedule))))
           :in-theory (e/d (fq468-final-rms-child-capture-clock)
                           (qfn-physical-clock qfn-regs-ok-at qfn-signals-ok-at qfn-range-at))
           :do-not-induct t))
  :rule-classes nil)
