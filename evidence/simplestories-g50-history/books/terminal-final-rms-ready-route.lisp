(in-package "SV")

(include-book "terminal-final-rms-result-calendar" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthm fq468-final-rms-ready-route-has-no-sample-overrides
   (implies (svex-envlists-ovtestsimilar (take 3 samples) '(nil nil nil))
            (svex-envlists-ovtestsimilar (take 1 samples) '(nil)))
   :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-ready-route-uses-an-unforced-low-sample
   (implies (fq468-final-rms-output-clock k envs outs)
            (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil)))
   :hints (("Goal"
            :use ((:instance fq468-final-rms-ready-route-has-no-sample-overrides
                             (samples (nthcdr k envs))))
            :in-theory (e/d (fq468-final-rms-output-clock fq468-g50-head-shell-live-clock
                             fq468-g50-head-shell-clock-environment)
                            ((:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)
                             svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval
                             fq468-final-rms-control-route-pin fq468-final-rms-result-route-pin
                             fq468-projection-tile-pin nth nthcdr take))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-final-rms-qualified-result-clock-opens-the-normalizer-ready-pin
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
    (implies (fq468-final-rms-output-clock k envs outs)
             (equal (fq468-final-rms-control-route-pin 'model-ready k outs) 1)))
  :hints (("Goal"
           :use ((:instance fq468-g50-final-rms-normalizer-controls-reach-the-shell (base-cycle k))
                 (:instance fq468-final-rms-ready-route-uses-an-unforced-low-sample
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm)))))
           :in-theory (e/d (fq468-final-rms-output-clock fq468-final-rms-control-route-pin
                            fq468-g50-head-shell-live-clock fq468-g50-head-shell-clock-environment)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr fix take
                            fq468-final-rms-result-route-pin
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))
           :do-not-induct t))
  :rule-classes nil)
