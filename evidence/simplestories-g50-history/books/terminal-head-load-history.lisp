(in-package "SV")

(include-book "terminal-head-load-cursor" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-g50-head-load-row-inputs (row k values envs outs)
  (let ((ram (fq468-g50-terminal-head-ram-view))
        (word (loghead 16 (nth row values))))
    (and (fq468-g50-head-load-clock k envs outs)
         (fq468-g50-head-load-clock (+ 2 k) envs outs)
         (equal (fq468-projection-scratch-cell 256 row ram k outs) word)
         (not (equal word 32768)))))

(defun fq468-g50-head-load-row-window (n row k values envs outs)
  (if (zp n)
      t
    (and (fq468-g50-head-load-row-inputs row k values envs outs)
         (fq468-g50-head-load-row-window (1- n) (+ 1 row) (+ 4 k) values envs outs))))

(local
 (defthm fq468-live-load-clocks-establish-the-relay-samples
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (ram (fq468-g50-terminal-head-ram-view))
          (word (loghead 16 (nth row values))))
     (implies (and (fq468-g50-head-load-cursors row phase exponent k outs)
                   (fq468-g50-head-load-clock k envs outs)
                   (< row 256)
                   (if (equal phase 18)
                       (equal (fq468-projection-scratch-cell 256 row ram k outs) word)
                     (and (equal (fq468-g50-head-load-word k outs) word)
                          (not (equal word 32768)))))
              (fq468-g50-head-relay-sample values exponent k envs outs)))
   :hints (("Goal"
            :use fq468-g50-live-head-load-cursors-open-both-activation-ready-pins
            :in-theory (e/d (fq468-g50-head-load-cursors fq468-g50-head-load-clock
                             fq468-g50-head-datapath-live fq468-g50-head-shell-live-clock
                             fq468-g50-head-shell-clock-environment fq468-g50-head-relay-sample
                             fq468-g50-head-relay-send-inputs fq468-g50-head-relay-datapath-clock
                             fq468-g50-terminal-head-shell-view fq468-g50-terminal-head-ram-view
                             fq468-g50-terminal-head-consumer-view fq468-g50-head-load-word
                             fq468-projection-tile-pin unsigned-byte-p integer-range-p)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr fix take
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                             fq468-projection-scratch-cell loghead))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-head-load-read-prepares-the-owned-send
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (word (loghead 16 (nth row values)))
         (send (+ 2 k)))
    (implies (and (fq468-g50-head-load-cursors row 18 exponent k outs)
                  (fq468-g50-head-load-row-inputs row k values envs outs)
                  (< row 256))
             (and (fq468-g50-head-relay-sample values exponent k envs outs)
                  (fq468-g50-head-load-cursors row 19 exponent send outs)
                  (equal (fq468-g50-head-load-word send outs) word))))
  :hints (("Goal"
           :use ((:instance fq468-live-load-clocks-establish-the-relay-samples (phase 18))
                 fq468-g50-head-relay-read-establishes-the-physical-frame-clock
                 (:instance fq468-g50-head-load-cursors-advance-together-only-on-the-physical-write (phase 18)))
           :in-theory (e/d (fq468-g50-head-load-row-inputs fq468-g50-head-load-word
                            fq468-g50-head-load-cursors fq468-terminal-relay-clock
                            fq468-g50-terminal-head-shell-view fq468-g50-terminal-head-ram-view
                            fq468-projection-tile-pin)
                           (fsm-eval g50-candidate-board-fsm fq468-g50-head-load-clock
                            fq468-g50-head-relay-sample lhs-eval-zx nth loghead
                            fq468-projection-scratch-cell unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-head-load-send-retires-the-owned-word
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (word (loghead 16 (nth row values))))
    (implies (and (fq468-g50-head-load-cursors row 19 exponent k outs)
                  (fq468-g50-head-load-clock k envs outs)
                  (< row 256)
                  (equal (fq468-g50-head-load-word k outs) word)
                  (not (equal word 32768)))
             (and (fq468-g50-head-relay-sample values exponent k envs outs)
                  (equal (fq468-projection-tile-pin 'write (fq468-terminal-head-job-fsm-output-map)
                                                      k outs) 1)
                  (fq468-g50-head-load-cursors (+ 1 row) (if (equal row 255) 20 18)
                                              exponent (+ 2 k) outs))))
  :hints (("Goal"
           :use ((:instance fq468-live-load-clocks-establish-the-relay-samples (phase 19))
                 (:instance fq468-g50-head-load-cursors-advance-together-only-on-the-physical-write
                            (phase 19)))
           :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-g50-head-load-cursors
                               fq468-g50-head-load-clock fq468-g50-head-load-word
                               fq468-projection-tile-pin fq468-g50-head-relay-sample nth loghead)
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq468-head-load-reads-and-sends-one-owned-row
   (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
     (implies (and (fq468-g50-head-load-cursors row 18 exponent k outs)
                   (fq468-g50-head-load-row-inputs row k values envs outs)
                   (< row 256))
              (and (fq468-g50-head-relay-sample values exponent k envs outs)
                   (fq468-g50-head-relay-sample values exponent (+ 2 k) envs outs)
                   (fq468-g50-head-load-cursors (+ 1 row) (if (equal row 255) 20 18)
                                               exponent (+ 4 k) outs))))
   :hints (("Goal"
            :use (fq468-g50-head-load-read-prepares-the-owned-send
                  (:instance fq468-g50-head-load-send-retires-the-owned-word (k (+ 2 k))))
            :in-theory (e/d (fq468-g50-head-load-row-inputs)
                            (fsm-eval g50-candidate-board-fsm fq468-g50-head-load-cursors
                             fq468-g50-head-load-clock fq468-g50-head-load-word fq468-g50-head-relay-sample
                             fq468-projection-scratch-cell nth loghead unsigned-byte-p))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-head-relay-samples-open-one-read-send-pair
   (implies (posp n)
            (equal (fq468-g50-head-relay-samples (* 2 n) k values exponent envs outs)
                   (and (fq468-g50-head-relay-sample values exponent k envs outs)
                        (fq468-g50-head-relay-sample values exponent (+ 2 k) envs outs)
                        (fq468-g50-head-relay-samples (* 2 (1- n)) (+ 4 k) values exponent
                                                     envs outs))))
   :hints (("Goal"
            :expand ((fq468-g50-head-relay-samples (* 2 n) k values exponent envs outs)
                     (fq468-g50-head-relay-samples (1- (* 2 n)) (+ 2 k) values exponent envs outs))
            :in-theory (disable fq468-g50-head-relay-samples fq468-g50-head-relay-sample)
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-head-load-window-derives-every-cursor-and-relay-sample
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
    (implies (and (natp n) (natp k) (natp row) (<= (+ row n) 256)
                  (fq468-g50-head-load-cursors row (if (equal row 256) 20 18) exponent k outs)
                  (fq468-g50-head-load-row-window n row k values envs outs))
             (and (fq468-g50-head-load-cursors (+ row n) (if (equal (+ row n) 256) 20 18)
                                               exponent (+ k (* 4 n)) outs)
                  (fq468-g50-head-relay-samples (* 2 n) k values exponent envs outs))))
  :hints (("Goal"
           :induct (fq468-g50-head-load-row-window n row k values envs
                                                 (fsm-eval envs initst (g50-candidate-board-fsm)))
           :in-theory (e/d (fq468-g50-head-load-row-window)
                           (fsm-eval g50-candidate-board-fsm fq468-g50-head-load-cursors
                            fq468-g50-head-load-row-inputs fq468-g50-head-relay-sample
                            fq468-g50-head-relay-samples))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (fq468-head-load-reads-and-sends-one-owned-row
                 (:instance fq468-head-relay-samples-open-one-read-send-pair
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm)))))
           :do-not-induct t)
          ("Subgoal *1/1"
           :in-theory (enable fq468-g50-head-relay-samples)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-head-load-from-row-zero-completes-256-ordered-writes
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (consumer (fq468-g50-terminal-head-consumer-view))
         (records (fq468-post-frame-input-records 512 k consumer outs)))
    (implies (and (natp k)
                  (fq468-g50-head-load-cursors 0 18 exponent k outs)
                  (fq468-g50-head-load-row-window 256 0 k values envs outs))
             (and (fq468-g50-head-load-cursors 256 20 exponent (+ 1024 k) outs)
                  (equal (len records) 256)
                  (equal records (fq468-post-frame-reference-records 256 0 values exponent)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-head-load-window-derives-every-cursor-and-relay-sample (n 256) (row 0))
                 (:instance fq468-g50-head-relay-captures-the-final-rms-frame-in-all-256-physical-writes (n 512)))
           :in-theory (e/d (fq468-g50-head-load-cursors fq468-g50-terminal-head-shell-view
                            fq468-projection-tile-pin)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth
                            fq468-g50-head-load-row-window fq468-g50-head-relay-samples
                            fq468-post-frame-input-records fq468-post-frame-reference-records))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-head-start-and-load-finish-with-the-retained-final-rms-frame
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (shell (fq468-head-start-shell-fsm-output-map))
         (dp (fq468-head-start-datapath-fsm-output-map))
         (consumer (fq468-g50-terminal-head-consumer-view))
         (exponent (fq468-projection-tile-pin 'exp-seen shell k outs))
         (start (+ 2 k))
         (load (+ 4 k))
         (records (fq468-post-frame-input-records 512 load consumer outs)))
    (implies (and (natp k)
                  (fq468-g50-head-shell-live-clock k envs outs)
                  (fq468-g50-head-offer-environment k envs outs)
                  (fq468-g50-head-start-route-open k envs outs)
                  (fq468-g50-head-datapath-live k envs outs)
                  (fq468-g50-head-datapath-can-start k outs)
                  (equal (fq468-projection-tile-pin 'phase-seen shell k outs) 16)
                  (unsigned-byte-p 8 exponent)
                  (fq468-g50-head-child-starts-live start envs outs)
                  (equal (fq468-projection-tile-pin 'hd-seen dp start outs) 0)
                  (fq468-g50-head-load-row-window 256 0 load values envs outs))
             (and (fq468-g50-head-load-cursors 256 20 exponent (+ 1028 k) outs)
                  (equal (len records) 256)
                  (equal records (fq468-post-frame-reference-records 256 0 values exponent)))))
  :hints (("Goal"
           :use (fq468-g50-head-start-initializes-all-three-load-cursors
                 (:instance fq468-g50-head-load-from-row-zero-completes-256-ordered-writes
                            (k (+ 4 k))
                            (exponent (fq468-projection-tile-pin 'exp-seen (fq468-head-start-shell-fsm-output-map)
                                        k (fsm-eval envs initst (g50-candidate-board-fsm))))))
           :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-projection-tile-pin
                               fq468-g50-head-load-cursors fq468-g50-head-load-row-window
                               fq468-g50-head-shell-live-clock fq468-g50-head-offer-environment
                               fq468-g50-head-start-route-open fq468-g50-head-datapath-live
                               fq468-g50-head-datapath-can-start fq468-g50-head-child-starts-live
                               fq468-post-frame-input-records fq468-post-frame-reference-records
                               unsigned-byte-p)
           :do-not-induct t))
  :rule-classes nil)
