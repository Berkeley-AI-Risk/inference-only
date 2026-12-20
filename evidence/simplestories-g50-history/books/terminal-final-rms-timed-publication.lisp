(in-package "SV")

(include-book "terminal-final-rms-timed-model-frame" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-final-rms-native-publication" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthm fq468-g50-layer-five-source-and-timed-head-groups-publish-the-modeled-step
  (let* ((outs (fq468-outputs envs initst))
         (edge (fq468-final-rms-input-edge-fsm-output-map))
         (source-exponent (fq468-projection-tile-pin 'exp-seen edge k outs))
         (frame (cons (logext 8 source-exponent) words))
         (normalized (acl2::fq468-final-rms-reference frame image))
         (values (cdr normalized))
         (exponent (car normalized))
         (exp-byte (loghead 8 exponent))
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
                  (fq468-g50-head-load-clock-window 256 load envs outs)
                  (fq468-g50-head-step-publication-window
                   cuts load selector-clocks after reply-clocks slot values exponent image engine tiles envs outs))
             (and (equal records (fq468-post-frame-reference-records 256 0 values exp-byte))
                  (fq468-g50-head-step-publication-result
                   load selector-clocks after reply-clocks slot values exponent image outs))))
  :hints (("Goal"
           :use (fq468-g50-final-rms-layer-five-load-supplies-the-modeled-divider-frame
                 (:instance fq468-g50-final-rms-consecutive-lane-clocks-establish-the-normalizer-windows
                            (prep (+ 2050 k))
                            (frame (cons (logext 8 (fq468-projection-tile-pin
                                                    'exp-seen (fq468-final-rms-input-edge-fsm-output-map)
                                                    k (fq468-outputs envs initst))) words)))
                 (:instance fq468-g50-final-rms-and-completed-head-groups-publish-the-modeled-step
                            (prep (+ 2050 k))
                            (frame (cons (logext 8 (fq468-projection-tile-pin
                                                    'exp-seen (fq468-final-rms-input-edge-fsm-output-map)
                                                    k (fq468-outputs envs initst))) words))
                            (ages (fq468-final-rms-consecutive-lane-ages 256 age))
                            (input-clocks (* 34 256))))
           :in-theory (e/d (fq468-g50-final-rms-complete-normalizer-window)
                           (fq468-outputs fq468-projection-tile-pin
                            fq468-g50-final-rms-layer-five-source-window
                            fq468-g50-final-rms-qualified-lane-and-output-windows
                            fq468-g50-final-rms-normalizer-windows fq468-g50-final-rms-modeled-vector-and-root
                            fq468-final-rms-consecutive-lane-ages acl2::fq468-final-rms-reference logext loghead
                            fq468-g50-final-rms-capture-position fq468-g50-final-rms-done-wait
                            fq468-g50-final-rms-done-clock fq468-g50-head-start-clock-pair
                            fq468-g50-head-load-clock-window fq468-post-frame-input-records
                            fq468-post-frame-reference-records fq468-g50-head-step-publication-window
                            fq468-g50-head-step-publication-result))
           :do-not-induct t))
  :rule-classes nil)
