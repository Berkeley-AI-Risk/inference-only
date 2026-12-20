(in-package "SV")

(include-book "terminal-final-rms-lane-calendar" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-final-rms-normalizer-capture-join" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-final-rms-model-output-codes" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-final-rms-root-to-lanes" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthm fq468-final-rms-input-history-is-a-three-field-record
   (let ((result (fq468-final-rms-raw-frame clocks k history outs)))
     (implies (equal history (list (first history) (second history) (third history)))
              (equal (list (first result) (second result) (third result)) result)))
   :hints (("Goal"
            :induct (fq468-final-rms-raw-frame clocks k history outs)
            :in-theory (enable fq468-final-rms-raw-frame-edge)))
   :rule-classes nil))

(defund fq468-g50-final-rms-normalizer-windows
    (prep image ages start input-clocks output-clocks envs outs)
  (let* ((capture (+ 2 start))
         (output (+ capture (* 2 input-clocks)))
         (normalizer-done (+ output (* 2 output-clocks))))
    (and (natp start) (natp input-clocks) (natp output-clocks)
         (fq468-g50-final-rms-ordered-lane-clocks ages 0 prep image envs outs)
         (equal (len ages) 256)
         (qfh-accepted-start start envs outs)
         (qfh-physical-window input-clocks capture envs outs)
         (fq468-final-rms-normalizer-capture-window input-clocks capture outs)
         (equal (fq468-final-rms-normalizer-input-calendar input-clocks capture outs)
                (fq468-g50-final-rms-offer-calendar ages prep))
         (qfh-physical-window output-clocks output envs outs)
         (fq468-final-rms-normalizer-drain-window output-clocks output outs)
         (equal (qfn-state-at normalizer-done outs) 10)
         (fq468-final-rms-output-window output-clocks output envs outs))))

(defund fq468-g50-final-rms-complete-normalizer-window
    (prep frame image ages start input-clocks output-clocks envs outs)
  (and (fq468-g50-final-rms-modeled-vector-and-root prep frame outs)
       (fq468-g50-final-rms-normalizer-windows prep image ages start input-clocks output-clocks envs outs)))

(defthm fq468-g50-final-rms-normalizer-retires-the-modeled-frame
  (let* ((outs (fq468-outputs envs initst))
         (output (+ 2 start (* 2 input-clocks)))
         (normalized (acl2::fq468-final-rms-reference frame image)))
    (implies (fq468-g50-final-rms-complete-normalizer-window
              prep frame image ages start input-clocks output-clocks envs outs)
             (equal (fq468-final-rms-output-records output-clocks output outs)
                    (fq468-final-rms-output-reference 256 0 (cdr normalized) (car normalized)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-final-rms-lane-offers-assemble-the-complete-model-raw-frame
                            (clocks input-clocks) (capture (+ 2 start)))
                 (:instance fq468-g50-accepted-final-rms-normalizer-start-provides-the-empty-history
                            (k start))
                 (:instance fq468-g50-final-rms-normalizer-invariant-follows-the-physical-clock-history
                            (n input-clocks) (k (+ 2 start)) (history '(nil nil 0)))
                 (:instance fq468-g50-final-rms-physical-handshakes-collect-the-accepted-normalizer-frame
                            (clocks input-clocks) (k (+ 2 start)) (history '(nil nil 0)))
                 (:instance fq468-final-rms-input-history-is-a-three-field-record
                            (clocks input-clocks) (k (+ 2 start)) (history '(nil nil 0))
                            (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-final-rms-completed-normalizer-supplies-the-shell-output-records
                            (n output-clocks) (k (+ 2 start (* 2 input-clocks)))
                            (values (acl2::fq468-final-rms-raw-values frame image))
                            (exps (acl2::ssv-repeat 256 (acl2::fq468-final-rms-source-exponent image)))))
           :in-theory (e/d (fq468-outputs fq468-g50-final-rms-complete-normalizer-window
                            fq468-g50-final-rms-normalizer-windows
                            fq468-g50-final-rms-modeled-vector-and-root
                            acl2::fq468-final-rms-reference acl2::ssv-normalize)
                           (fsm-eval g50-candidate-board-fsm qfh-accepted-start qfh-invariant qfh-history
                            qfh-physical-window qfn-state-at fqdf-p fq468-final-rms-pack-vector-prefix
                            acl2::rp-capturable-mantissas acl2::ssv-isqrt acl2::ssv-rms-radicand
                            fq468-g50-final-rms-ordered-lane-clocks fq468-g50-final-rms-offer-calendar
                            fq468-final-rms-normalizer-capture-window fq468-final-rms-normalizer-input-calendar
                            fq468-final-rms-normalizer-drain-window fq468-final-rms-raw-frame
                            fq468-final-rms-output-window fq468-final-rms-output-records
                            fq468-final-rms-output-reference acl2::fq468-final-rms-raw-values
                            acl2::fq468-final-rms-source-exponent acl2::ssv-normalize-mixed acl2::ssv-repeat))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-final-rms-modeled-frame-supplies-all-physical-head-activations
  (let* ((outs (fq468-outputs envs initst))
         (output (+ 2 start (* 2 input-clocks)))
         (normalized (acl2::fq468-final-rms-reference frame image))
         (values (cdr normalized))
         (exp-byte (loghead 8 (car normalized)))
         (captured (+ output (* 2 output-clocks)))
         (done (+ captured (* 2 wait)))
         (head (+ 2 done))
         (load (+ 4 head))
         (consumer (fq468-g50-terminal-head-consumer-view))
         (records (fq468-post-frame-input-records 512 load consumer outs)))
    (implies (and (fq468-g50-final-rms-complete-normalizer-window
                   prep frame image ages start input-clocks output-clocks envs outs)
                  (natp wait)
                  (fq468-g50-final-rms-capture-position 0 exp-byte output outs)
                  (fq468-g50-final-rms-done-wait wait captured envs outs)
                  (fq468-g50-final-rms-done-clock t done envs outs)
                  (fq468-g50-head-start-clock-pair head envs outs)
                  (fq468-g50-head-load-clock-window 256 load envs outs))
             (and (fq468-g50-head-load-cursors 256 20 exp-byte (+ 1024 load) outs)
                  (equal (len records) 256)
                  (equal records (fq468-post-frame-reference-records 256 0 values exp-byte)))))
  :hints (("Goal"
           :use (fq468-g50-final-rms-normalizer-retires-the-modeled-frame
                 fq468-final-rms-model-normalized-frame-has-256-legal-output-codes
                 (:instance fq468-g50-final-rms-result-window-owns-the-vocabulary-head-load
                            (clocks output-clocks) (k (+ 2 start (* 2 input-clocks)))
                            (frame (cdr (acl2::fq468-final-rms-reference frame image)))
                            (exponent (car (acl2::fq468-final-rms-reference frame image)))))
           :in-theory (e/d (fq468-outputs fq468-g50-final-rms-complete-normalizer-window
                            fq468-g50-final-rms-normalizer-windows
                            fq468-g50-final-rms-modeled-vector-and-root)
                           (fsm-eval g50-candidate-board-fsm qfh-accepted-start qfh-physical-window
                            qfn-state-at fqdf-p fq468-final-rms-pack-vector-prefix
                            acl2::rp-capturable-mantissas acl2::ssv-isqrt acl2::ssv-rms-radicand
                            acl2::fq468-final-rms-reference len loghead
                            fq468-g50-final-rms-ordered-lane-clocks fq468-g50-final-rms-offer-calendar
                            fq468-final-rms-normalizer-capture-window fq468-final-rms-normalizer-input-calendar
                            fq468-final-rms-normalizer-drain-window fq468-final-rms-output-window
                            fq468-final-rms-output-records fq468-final-rms-output-reference
                            fq468-g50-final-rms-capture-position fq468-g50-final-rms-done-wait
                            fq468-g50-final-rms-done-clock fq468-g50-head-start-clock-pair
                            fq468-g50-head-load-clock-window fq468-g50-head-load-cursors
                            fq468-post-frame-input-records fq468-post-frame-reference-records))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-layer-five-source-supplies-the-normalized-head-activations
  (let* ((outs (fq468-outputs envs initst))
         (edge (fq468-final-rms-input-edge-fsm-output-map))
         (exponent (fq468-projection-tile-pin 'exp-seen edge k outs))
         (frame (cons (logext 8 exponent) words))
         (normalized (acl2::fq468-final-rms-reference frame image))
         (exp-byte (loghead 8 (car normalized)))
         (output (+ 2 start (* 2 input-clocks)))
         (captured (+ output (* 2 output-clocks)))
         (done (+ captured (* 2 wait)))
         (head (+ 2 done))
         (load (+ 4 head))
         (consumer (fq468-g50-terminal-head-consumer-view))
         (records (fq468-post-frame-input-records 512 load consumer outs)))
    (implies (and (fq468-g50-final-rms-layer-five-source-window k words envs outs)
                  (fq468-g50-final-rms-normalizer-windows
                   (+ 2050 k) image ages start input-clocks output-clocks envs outs)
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
                 (:instance fq468-g50-final-rms-modeled-frame-supplies-all-physical-head-activations
                            (prep (+ 2050 k))
                            (frame (cons (logext 8 (fq468-projection-tile-pin
                                                    'exp-seen (fq468-final-rms-input-edge-fsm-output-map)
                                                    k (fq468-outputs envs initst))) words))))
           :in-theory (e/d (fq468-g50-final-rms-complete-normalizer-window)
                           (fq468-outputs fq468-projection-tile-pin
                            fq468-g50-final-rms-layer-five-source-window fq468-g50-final-rms-normalizer-windows
                            fq468-g50-final-rms-modeled-vector-and-root
                            acl2::fq468-final-rms-reference logext loghead
                            fq468-g50-final-rms-capture-position fq468-g50-final-rms-done-wait
                            fq468-g50-final-rms-done-clock fq468-g50-head-start-clock-pair
                            fq468-g50-head-load-clock-window fq468-g50-head-load-cursors
                            fq468-post-frame-input-records fq468-post-frame-reference-records))
           :do-not-induct t))
  :rule-classes nil)
