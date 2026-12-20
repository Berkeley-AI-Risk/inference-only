(in-package "SV")

(include-book "terminal-head-shell-start-native" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-head-job-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-g50-head-job-live (k envs outs)
  (let ((job (fq468-terminal-head-job-fsm-output-map)))
    (and (fq468-g50-head-shell-clock-environment k envs outs)
         (equal (fq468-projection-tile-pin 'rl-seen job k outs) 1)
         (equal (fq468-projection-tile-pin 'rr-seen job (+ 1 k) outs) 1)
         (equal (fq468-projection-tile-pin 'ra-seen job (+ 2 k) outs) 1)
         (equal (fq468-projection-tile-pin 'lock-seen job k outs) 1)
         (equal (fq468-projection-tile-pin 'clear-seen job k outs) 0)
         (equal (fq468-projection-tile-pin 'up-seen job k outs) 0)
         (equal (fq468-projection-tile-pin 'fail-seen job k outs) 0)
         (equal (fq468-projection-tile-pin 'sf-seen job k outs) 0)
         (equal (fq468-projection-tile-pin 'ef-seen job k outs) 0)
         (equal (fq468-projection-tile-pin 'we-seen job k outs) 0)
         (equal (fq468-projection-tile-pin 're-seen job k outs) 0)
         (equal (fq468-projection-tile-pin 'ge-seen job k outs) 0)
         (equal (fq468-projection-tile-pin 'sd-seen job k outs) 0)
         (equal (fq468-projection-tile-pin 'ed-seen job k outs) 0))))

(defund fq468-g50-head-child-starts-live (k envs outs)
  (let ((shell (fq468-head-start-shell-fsm-output-map))
        (job (fq468-terminal-head-job-fsm-output-map))
        (argmax (fq468-g50-head-argmax-clock-view)))
    (and (fq468-g50-head-shell-live-clock k envs outs)
         (fq468-g50-head-offer-environment k envs outs)
         (fq468-g50-head-datapath-live k envs outs)
         (fq468-g50-head-job-live k envs outs)
         (fq468-g50-head-selector-environment k envs outs)
         (fq468-g50-head-selector-live-sample k outs)
         (unsigned-byte-p 8 (fq468-projection-tile-pin 'row-seen shell k outs))
         (equal (fq468-projection-tile-pin 'phase-seen job k outs) 0)
         (equal (fq468-projection-tile-pin 'phase argmax k outs) 0))))

(local
 (defthm fq468-live-head-argmax-starts-a-scan
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (shell (fq468-head-start-shell-fsm-output-map))
          (argmax (fq468-g50-head-argmax-clock-view))
          (exponent (fq468-projection-tile-pin 'exp-seen shell k outs))
          (next (+ 2 k)))
     (implies (and (fq468-g50-head-shell-live-clock k envs outs)
                   (fq468-g50-head-offer-environment k envs outs)
                   (fq468-g50-head-selector-environment k envs outs)
                   (fq468-g50-head-selector-live-sample k outs)
                   (equal (fq468-projection-tile-pin 'phase-seen shell k outs) 17)
                   (equal (fq468-projection-tile-pin 'phase argmax k outs) 0)
                   (unsigned-byte-p 8 (fq468-projection-tile-pin 'row-seen shell k outs))
                   (unsigned-byte-p 8 exponent))
              (and (equal (fq468-projection-tile-pin 'argmax-transfer shell k outs) 1)
                   (equal (fq468-projection-tile-pin 'phase-seen shell next outs) 18)
                   (equal (fq468-projection-tile-pin 'row-seen shell next outs) 0)
                   (equal (fq468-projection-tile-pin 'exp-seen shell next outs) exponent)
                   (equal (fq468-projection-tile-pin 'phase argmax next outs) 1)
                   (equal (fq468-projection-tile-pin 'expected-row argmax next outs) 0)
                   (equal (fq468-projection-tile-pin 'best-valid argmax next outs) 0))))
   :hints (("Goal"
            :use ((:instance fq468-g50-live-shell-offers-argmax-start (base-cycle k))
                  (:instance fq468-g50-head-start-opens-an-empty-ordered-scan
                             (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                  (:instance fq468-g50-shell-argmax-start-opens-the-head-frame-at-row-zero
                             (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
            :in-theory (e/d (fq468-g50-head-shell-live-clock fq468-g50-head-shell-clock-environment
                             fq468-g50-head-offer-environment fq468-g50-head-selector-environment
                             fq468-g50-head-selector-live-sample fq468-g50-head-argmax-clock-view
                             fq468-projection-tile-pin)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr fix take
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                             unsigned-byte-p))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-live-head-projection-starts-job-seven
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (dp (fq468-head-start-datapath-fsm-output-map))
          (job (fq468-terminal-head-job-fsm-output-map))
          (exp (fq468-projection-tile-pin 'saved-seen dp k outs))
          (next (+ 2 k)))
     (implies (and (fq468-g50-head-offer-environment k envs outs)
                   (fq468-g50-head-datapath-live k envs outs)
                   (fq468-g50-head-job-live k envs outs)
                   (equal (fq468-projection-tile-pin 'phase-seen job k outs) 0)
                   (equal (fq468-projection-tile-pin 'phase-seen dp k outs) 8)
                   (equal (fq468-projection-tile-pin 'started-seen dp k outs) 0)
                   (unsigned-byte-p 8 exp))
              (and (equal (fq468-projection-tile-pin 'take-seen dp k outs) 0)
                   (equal (fq468-projection-tile-pin 'ready-seen dp k outs) 1)
                   (equal (fq468-projection-tile-pin 'start-transfer job k outs) 1)
                   (equal (fq468-projection-tile-pin 'phase-seen job next outs) 1)
                   (equal (fq468-projection-tile-pin 'exp-seen job next outs) exp)
                   (equal (fq468-projection-tile-pin 'row-seen job next outs) 0)
                   (equal (fq468-projection-tile-pin 'layer-seen job next outs) 7)
                   (equal (fq468-projection-tile-pin 'job-seen job next outs) 7)
                   (equal (fq468-projection-tile-pin 'rows-seen job next outs) 4019)
                   (equal (fq468-projection-tile-pin 'cols-seen job next outs) 256)
                   (equal (fq468-projection-tile-pin 'groups-seen job next outs) 63))))
   :hints (("Goal"
            :use ((:instance fq468-g50-unstarted-head-offers-the-fixed-job-before-any-activation (base-cycle k))
                  (:instance fq468-g50-head-projection-start-latches-its-exponent-and-fixed-shape
                             (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
            :in-theory (e/d (fq468-g50-head-offer-environment fq468-g50-head-datapath-live
                             fq468-g50-head-job-live fq468-g50-head-shell-clock-environment
                             fq468-projection-tile-pin)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr fix take
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                             unsigned-byte-p))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-head-child-starts-latch-the-exponent-and-open-row-zero
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (shell (fq468-head-start-shell-fsm-output-map))
         (dp (fq468-head-start-datapath-fsm-output-map))
         (job (fq468-terminal-head-job-fsm-output-map))
         (argmax (fq468-g50-head-argmax-clock-view))
         (exponent (fq468-projection-tile-pin 'exp-seen shell k outs))
         (next (+ 2 k)))
    (implies (and (fq468-g50-head-child-starts-live k envs outs)
                  (equal (fq468-projection-tile-pin 'phase-seen shell k outs) 17)
                  (unsigned-byte-p 8 exponent)
                  (equal (fq468-projection-tile-pin 'phase-seen dp k outs) 8)
                  (equal (fq468-projection-tile-pin 'saved-seen dp k outs) exponent)
                  (equal (fq468-projection-tile-pin 'row-seen dp k outs) 0)
                  (equal (fq468-projection-tile-pin 'done-seen dp k outs) 0)
                  (equal (fq468-projection-tile-pin 'started-seen dp k outs) 0)
                  (equal (fq468-projection-tile-pin 'hd-seen dp k outs) 0))
             (and (equal (fq468-projection-tile-pin 'argmax-transfer shell k outs) 1)
                  (equal (fq468-projection-tile-pin 'start-transfer job k outs) 1)
                  (equal (fq468-projection-tile-pin 'phase-seen shell next outs) 18)
                  (equal (fq468-projection-tile-pin 'row-seen shell next outs) 0)
                  (equal (fq468-projection-tile-pin 'exp-seen shell next outs) exponent)
                  (equal (fq468-projection-tile-pin 'phase-seen dp next outs) 8)
                  (equal (fq468-projection-tile-pin 'saved-seen dp next outs) exponent)
                  (equal (fq468-projection-tile-pin 'row-seen dp next outs) 0)
                  (equal (fq468-projection-tile-pin 'done-seen dp next outs) 0)
                  (equal (fq468-projection-tile-pin 'started-seen dp next outs) 1)
                  (equal (fq468-projection-tile-pin 'phase-seen job next outs) 1)
                  (equal (fq468-projection-tile-pin 'exp-seen job next outs) exponent)
                  (equal (fq468-projection-tile-pin 'row-seen job next outs) 0)
                  (equal (fq468-projection-tile-pin 'layer-seen job next outs) 7)
                  (equal (fq468-projection-tile-pin 'job-seen job next outs) 7)
                  (equal (fq468-projection-tile-pin 'rows-seen job next outs) 4019)
                  (equal (fq468-projection-tile-pin 'cols-seen job next outs) 256)
                  (equal (fq468-projection-tile-pin 'groups-seen job next outs) 63)
                  (equal (fq468-projection-tile-pin 'phase argmax next outs) 1)
                  (equal (fq468-projection-tile-pin 'expected-row argmax next outs) 0)
                  (equal (fq468-projection-tile-pin 'best-valid argmax next outs) 0))))
  :hints (("Goal"
           :use (fq468-live-head-argmax-starts-a-scan fq468-live-head-projection-starts-job-seven
                 (:instance fq468-g50-datapath-head-load-retains-the-exponent-and-advances-on-transfer
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-g50-head-child-starts-live fq468-g50-head-datapath-live
                            fq468-g50-head-shell-clock-environment fq468-projection-tile-pin)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr fix take
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            fq468-g50-head-shell-live-clock fq468-g50-head-job-live
                            fq468-g50-head-selector-environment fq468-g50-head-selector-live-sample
                            fq468-g50-head-offer-environment unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-retained-final-rms-exponent-reaches-the-empty-head-load
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (shell (fq468-head-start-shell-fsm-output-map))
         (dp (fq468-head-start-datapath-fsm-output-map))
         (job (fq468-terminal-head-job-fsm-output-map))
         (argmax (fq468-g50-head-argmax-clock-view))
         (exponent (fq468-projection-tile-pin 'exp-seen shell k outs))
         (start (+ 2 k))
         (load (+ 4 k)))
    (implies (and (fq468-g50-head-shell-live-clock k envs outs)
                  (fq468-g50-head-offer-environment k envs outs)
                  (fq468-g50-head-start-route-open k envs outs)
                  (fq468-g50-head-datapath-live k envs outs)
                  (fq468-g50-head-datapath-can-start k outs)
                  (equal (fq468-projection-tile-pin 'phase-seen shell k outs) 16)
                  (unsigned-byte-p 8 exponent)
                  (fq468-g50-head-child-starts-live start envs outs)
                  (equal (fq468-projection-tile-pin 'hd-seen dp start outs) 0))
             (and (equal (fq468-projection-tile-pin 'head-transfer shell k outs) 1)
                  (equal (fq468-projection-tile-pin 'argmax-transfer shell start outs) 1)
                  (equal (fq468-projection-tile-pin 'start-transfer job start outs) 1)
                  (equal (fq468-projection-tile-pin 'phase-seen shell load outs) 18)
                  (equal (fq468-projection-tile-pin 'row-seen shell load outs) 0)
                  (equal (fq468-projection-tile-pin 'exp-seen shell load outs) exponent)
                  (equal (fq468-projection-tile-pin 'phase-seen dp load outs) 8)
                  (equal (fq468-projection-tile-pin 'saved-seen dp load outs) exponent)
                  (equal (fq468-projection-tile-pin 'row-seen dp load outs) 0)
                  (equal (fq468-projection-tile-pin 'done-seen dp load outs) 0)
                  (equal (fq468-projection-tile-pin 'started-seen dp load outs) 1)
                  (equal (fq468-projection-tile-pin 'phase-seen job load outs) 1)
                  (equal (fq468-projection-tile-pin 'exp-seen job load outs) exponent)
                  (equal (fq468-projection-tile-pin 'row-seen job load outs) 0)
                  (equal (fq468-projection-tile-pin 'layer-seen job load outs) 7)
                  (equal (fq468-projection-tile-pin 'job-seen job load outs) 7)
                  (equal (fq468-projection-tile-pin 'rows-seen job load outs) 4019)
                  (equal (fq468-projection-tile-pin 'cols-seen job load outs) 256)
                  (equal (fq468-projection-tile-pin 'groups-seen job load outs) 63)
                  (equal (fq468-projection-tile-pin 'phase argmax load outs) 1)
                  (equal (fq468-projection-tile-pin 'expected-row argmax load outs) 0)
                  (equal (fq468-projection-tile-pin 'best-valid argmax load outs) 0))))
  :hints (("Goal"
           :use (fq468-g50-head-start-delivers-the-retained-final-rms-exponent
                 (:instance fq468-g50-head-child-starts-latch-the-exponent-and-open-row-zero (k (+ 2 k))))
           :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-g50-head-child-starts-live
                               fq468-g50-head-datapath-live fq468-g50-head-shell-live-clock
                               fq468-g50-head-offer-environment fq468-g50-head-start-route-open
                               fq468-g50-head-datapath-can-start
                               unsigned-byte-p)
           :do-not-induct t))
  :rule-classes nil)
