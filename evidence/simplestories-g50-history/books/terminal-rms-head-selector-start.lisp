(in-package "SV")

(include-book "terminal-rms-head-load" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-greedy-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-g50-head-selector-starts-at-row-zero (k outs)
  (let ((argmax (fq468-g50-head-argmax-clock-view)))
    (and (equal (fq468-projection-tile-pin 'phase argmax k outs) 1)
         (equal (fq468-projection-tile-pin 'expected-row argmax k outs) 0)
         (not (fq468-head-best-row argmax k outs)))))

(local
 (defthm fq468-head-start-clears-the-selector-incumbent
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (shell (fq468-head-start-shell-fsm-output-map))
          (exponent (fq468-projection-tile-pin 'exp-seen shell k outs)))
     (implies (and (fq468-g50-head-start-clock-pair k envs outs)
                   (equal (fq468-projection-tile-pin 'phase-seen shell k outs) 16)
                   (unsigned-byte-p 8 exponent))
              (fq468-g50-head-selector-starts-at-row-zero (+ 4 k) outs)))
   :hints (("Goal"
            :use (fq468-g50-head-start-delivers-the-retained-final-rms-exponent
                  (:instance fq468-g50-head-child-starts-latch-the-exponent-and-open-row-zero
                             (k (+ 2 k))))
            :in-theory (e/d (fq468-g50-head-selector-starts-at-row-zero fq468-head-best-row
                             fq468-g50-head-start-clock-pair)
                            (fsm-eval g50-candidate-board-fsm fq468-projection-tile-pin
                             fq468-g50-head-shell-live-clock fq468-g50-head-offer-environment
                             fq468-g50-head-child-starts-live fq468-g50-head-start-route-open
                             fq468-g50-head-datapath-live fq468-g50-head-datapath-can-start
                             unsigned-byte-p))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-final-rms-capture-starts-the-vocabulary-selector-with-no-incumbent
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (captured (+ k (* 2 (len schedule))))
         (done (+ captured (* 2 wait)))
         (head (+ 2 done))
         (load (+ 4 head))
         (shell (fq468-head-start-shell-fsm-output-map)))
    (implies (and (natp k) (natp wait) (unsigned-byte-p 8 exponent)
                  (equal (fq468-final-rms-accepted-rows schedule) 256)
                  (fq468-g50-final-rms-capture-position 0 exponent k outs)
                  (fq468-g50-final-rms-capture-window schedule 0 frame exponent k envs outs)
                  (fq468-g50-final-rms-done-wait wait captured envs outs)
                  (fq468-g50-final-rms-done-clock t done envs outs)
                  (fq468-g50-head-start-clock-pair head envs outs))
             (and (equal (fq468-projection-tile-pin 'exp-seen shell head outs) exponent)
                  (fq468-g50-head-selector-starts-at-row-zero load outs))))
  :hints (("Goal"
           :use (fq468-g50-final-rms-capture-establishes-the-complete-head-source
                 (:instance fq468-head-start-clears-the-selector-incumbent
                            (k (+ 2 k (* 2 (len schedule)) (* 2 wait)))))
           :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-projection-tile-pin len
                               fq468-final-rms-accepted-rows fq468-g50-final-rms-capture-position
                               fq468-g50-final-rms-capture-window fq468-g50-final-rms-done-wait
                               fq468-g50-final-rms-done-clock fq468-g50-head-start-clock-pair
                               fq468-g50-head-selector-starts-at-row-zero unsigned-byte-p)
           :do-not-induct t))
  :rule-classes nil)
