(in-package "SV")

(include-book "terminal-final-rms-input-qualification" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-final-rms-model-frame" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-g50-final-rms-qualified-lane-and-output-windows
    (prep image age start output-clocks envs outs)
  (let* ((capture (+ 2 start))
         (input-clocks (* 34 256))
         (output (+ capture (* 2 input-clocks)))
         (done (+ output (* 2 output-clocks))))
    (and (natp age) (natp prep) (natp start) (natp output-clocks)
         (equal capture (fq468-final-rms-lane-read-phase prep age))
         (fq468-g50-final-rms-ordered-lane-clocks
          (fq468-final-rms-consecutive-lane-ages 256 age) 0 prep image envs outs)
         (qfh-accepted-start start envs outs)
         (equal (qfn-h-flayer-at start outs) 5)
         (equal (qfn-h-inv-at start outs) 0)
         (fq468-final-rms-child-capture-control-window input-clocks capture envs outs)
         (qfh-physical-window output-clocks output envs outs)
         (fq468-final-rms-normalizer-drain-window output-clocks output outs)
         (equal (qfn-state-at done outs) 10)
         (fq468-final-rms-output-window output-clocks output envs outs))))

(defthm fq468-g50-final-rms-consecutive-lane-clocks-establish-the-normalizer-windows
  (let* ((outs (fq468-outputs envs initst))
         (ages (fq468-final-rms-consecutive-lane-ages 256 age)))
    (implies (and (fq468-g50-final-rms-modeled-vector-and-root prep frame outs)
                  (fq468-g50-final-rms-qualified-lane-and-output-windows
                   prep image age start output-clocks envs outs))
             (fq468-g50-final-rms-normalizer-windows
              prep image ages start (* 34 256) output-clocks envs outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-final-rms-child-start-opens-the-empty-layer-five-capture (k start))
                 fq468-g50-final-rms-complete-modeled-lane-sequence-derives-the-normalizer-input-calendar
                 (:instance fq468-g50-final-rms-modeled-lanes-establish-the-consecutive-child-capture-window
                            (n 256) (row 0))
                 (:instance fq468-g50-final-rms-ordered-child-inputs-exclude-a-restart-and-result-consumption
                            (schedule (fq468-final-rms-consecutive-input-schedule 256))
                            (row 0) (k (+ 2 start)))
                 (:instance fq468-g50-final-rms-child-control-window-qualifies-the-physical-clocks
                            (n (* 34 256)) (k (+ 2 start)) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-outputs fq468-g50-final-rms-qualified-lane-and-output-windows
                            fq468-g50-final-rms-normalizer-windows)
                           (fsm-eval g50-candidate-board-fsm qfh-physical-window qfh-accepted-start
                            fq468-g50-final-rms-modeled-vector-and-root fq468-g50-final-rms-ordered-lane-clocks
                            fq468-final-rms-lane-read-phase fq468-g50-final-rms-offer-calendar
                            fq468-final-rms-child-capture-control-window fq468-final-rms-child-capture-position
                            fq468-final-rms-child-capture-window fq468-final-rms-output-window qfn-state-at
                            fq468-final-rms-consecutive-lane-ages fq468-final-rms-consecutive-input-schedule
                            (:e fq468-final-rms-consecutive-input-schedule)
                            fq468-final-rms-normalizer-capture-window fq468-final-rms-normalizer-input-calendar
                            fq468-final-rms-normalizer-drain-window len))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-layer-five-source-and-ordered-lane-clocks-supply-the-head-activations
  (let* ((outs (fq468-outputs envs initst))
         (edge (fq468-final-rms-input-edge-fsm-output-map))
         (exponent (fq468-projection-tile-pin 'exp-seen edge k outs))
         (frame (cons (logext 8 exponent) words))
         (normalized (acl2::fq468-final-rms-reference frame image))
         (exp-byte (loghead 8 (car normalized)))
         (output (+ 2 start (* 2 34 256)))
         (captured (+ output (* 2 output-clocks)))
         (done (+ captured (* 2 wait)))
         (head (+ 2 done))
         (load (+ 4 head))
         (consumer (fq468-g50-terminal-head-consumer-view))
         (records (fq468-post-frame-input-records 512 load consumer outs)))
    (implies (and (fq468-g50-final-rms-layer-five-source-window k words envs outs)
                  (fq468-g50-final-rms-qualified-lane-and-output-windows
                   (+ 2050 k) image age start output-clocks envs outs)
                  (natp wait)
                  (fq468-g50-final-rms-capture-position 0 exp-byte output outs)
                  (fq468-g50-final-rms-done-wait wait captured envs outs)
                  (fq468-g50-final-rms-done-clock t done envs outs)
                  (fq468-g50-head-start-clock-pair head envs outs)
                  (fq468-g50-head-load-clock-window 256 load envs outs))
             (and (fq468-g50-head-load-cursors 256 20 exp-byte (+ 1024 load) outs)
                  (equal (len records) 256)
                  (equal records (fq468-post-frame-reference-records 256 0 (cdr normalized) exp-byte)))))
  :hints (("Goal"
           :use (fq468-g50-final-rms-layer-five-load-supplies-the-modeled-divider-frame
                 (:instance fq468-g50-final-rms-consecutive-lane-clocks-establish-the-normalizer-windows
                            (prep (+ 2050 k))
                            (frame (cons (logext 8 (fq468-projection-tile-pin
                                                    'exp-seen (fq468-final-rms-input-edge-fsm-output-map)
                                                    k (fq468-outputs envs initst))) words)))
                 (:instance fq468-g50-layer-five-source-supplies-the-normalized-head-activations
                            (ages (fq468-final-rms-consecutive-lane-ages 256 age))
                            (input-clocks (* 34 256))))
           :in-theory (disable fq468-outputs fq468-projection-tile-pin
                               fq468-g50-final-rms-layer-five-source-window
                               fq468-g50-final-rms-qualified-lane-and-output-windows
                               fq468-g50-final-rms-normalizer-windows fq468-g50-final-rms-modeled-vector-and-root
                               fq468-final-rms-consecutive-lane-ages acl2::fq468-final-rms-reference logext loghead
                               fq468-g50-final-rms-capture-position fq468-g50-final-rms-done-wait
                               fq468-g50-final-rms-done-clock fq468-g50-head-start-clock-pair
                               fq468-g50-head-load-clock-window fq468-g50-head-load-cursors
                               fq468-post-frame-input-records fq468-post-frame-reference-records)
           :do-not-induct t))
  :rule-classes nil)
