(in-package "SV")

(include-book "terminal-head-source-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthm fq468-captured-result-codes-are-legal-for-head-load
   (implies (and (natp row) (natp column)
                 (<= row column)
                 (< column (+ row (fq468-final-rms-accepted-rows schedule)))
                 (fq468-g50-final-rms-capture-window schedule row frame exponent k envs outs))
            (not (equal (loghead 16 (nth column frame)) 32768)))
   :hints (("Goal"
            :induct (fq468-g50-final-rms-capture-window schedule row frame exponent k envs outs)
            :in-theory (disable fq468-g50-final-rms-result-clock loghead nth)
            :do-not '(generalize eliminate-destructors))
           ("Subgoal *1/2"
            :in-theory (enable fq468-g50-final-rms-result-clock)
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-capture-and-head-start-observe-the-same-registers
   (let ((shell (fq468-head-start-shell-fsm-output-map)))
     (and (equal (fq468-g50-final-rms-capture-pin 'phase-seen k outs)
                 (fq468-projection-tile-pin 'phase-seen shell k outs))
          (equal (fq468-g50-final-rms-capture-pin 'stored-seen k outs)
                 (fq468-projection-tile-pin 'exp-seen shell k outs))))
   :hints (("Goal"
            :in-theory (e/d (fq468-g50-final-rms-capture-pin fq468-projection-tile-pin)
                            (lhs-eval-zx nth))))
   :rule-classes nil))

(defthm fq468-g50-final-rms-capture-establishes-the-complete-head-source
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (captured (+ k (* 2 (len schedule))))
         (done (+ captured (* 2 wait)))
         (head (+ 2 done))
         (shell (fq468-head-start-shell-fsm-output-map)))
    (implies (and (natp k) (natp wait) (unsigned-byte-p 8 exponent)
                  (equal (fq468-final-rms-accepted-rows schedule) 256)
                  (fq468-g50-final-rms-capture-position 0 exponent k outs)
                  (fq468-g50-final-rms-capture-window schedule 0 frame exponent k envs outs)
                  (fq468-g50-final-rms-done-wait wait captured envs outs)
                  (fq468-g50-final-rms-done-clock t done envs outs))
             (and (equal (fq468-projection-tile-pin 'phase-seen shell head outs) 16)
                  (equal (fq468-projection-tile-pin 'exp-seen shell head outs) exponent)
                  (fq468-g50-head-source-contains-frame frame head outs))))
  :hints (("Goal"
           :expand ((:free (time observations)
                     (fq468-g50-head-source-contains-frame frame time observations)))
           :use ((:instance fq468-final-rms-capture-and-head-start-observe-the-same-registers
                            (k (+ 2 k (* 2 (len schedule)) (* 2 wait)))
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-captured-result-codes-are-legal-for-head-load
                            (row 0)
                            (column (fq468-g50-head-source-contains-frame-witness
                                     frame (+ 2 k (* 2 (len schedule)) (* 2 wait))
                                     (fsm-eval envs initst (g50-candidate-board-fsm))))
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-g50-final-rms-complete-frame-reaches-head-start-after-done
                            (column 0))
                 (:instance fq468-g50-final-rms-complete-frame-reaches-head-start-after-done
                            (column (fq468-g50-head-source-contains-frame-witness
                                     frame (+ 2 k (* 2 (len schedule)) (* 2 wait))
                                     (fsm-eval envs initst (g50-candidate-board-fsm))))))
           :in-theory (e/d (unsigned-byte-p integer-range-p)
                           (fsm-eval g50-candidate-board-fsm fq468-g50-head-source-cell
                            fq468-g50-final-rms-capture-position fq468-g50-final-rms-capture-window
                            fq468-g50-final-rms-capture-pin fq468-projection-tile-pin
                            fq468-g50-final-rms-done-wait fq468-g50-final-rms-done-clock
                            fq468-final-rms-accepted-rows len loghead nth))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-g50-head-start-clock-pair (k envs outs)
  (let ((dp (fq468-head-start-datapath-fsm-output-map))
        (child (+ 2 k)))
    (and (fq468-g50-head-shell-live-clock k envs outs)
         (fq468-g50-head-offer-environment k envs outs)
         (fq468-g50-head-start-route-open k envs outs)
         (fq468-g50-head-datapath-live k envs outs)
         (fq468-g50-head-datapath-can-start k outs)
         (fq468-g50-head-child-starts-live child envs outs)
         (equal (fq468-projection-tile-pin 'hd-seen dp child outs) 0))))

(local
 (defthm fq468-head-start-pair-preserves-the-source-frame
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (shell (fq468-head-start-shell-fsm-output-map))
          (exp (fq468-projection-tile-pin 'exp-seen shell k outs)))
     (implies (and (fq468-g50-head-start-clock-pair k envs outs)
                   (equal (fq468-projection-tile-pin 'phase-seen shell k outs) 16)
                   (unsigned-byte-p 8 exp)
                   (fq468-g50-head-source-contains-frame frame k outs))
              (and (fq468-g50-head-source-contains-frame frame (+ 4 k) outs)
                   (fq468-g50-head-load-cursors 0 18 exp (+ 4 k) outs))))
   :hints (("Goal"
            :use (fq468-g50-head-start-delivers-the-retained-final-rms-exponent
                  fq468-g50-head-start-initializes-all-three-load-cursors
                  (:instance fq468-g50-head-source-frame-holds-outside-capture (values frame))
                  (:instance fq468-g50-head-source-frame-holds-outside-capture
                             (values frame) (k (+ 2 k))))
            :in-theory (e/d (fq468-g50-head-start-clock-pair fq468-g50-head-child-starts-live
                             fq468-g50-head-shell-live-clock)
                            (fsm-eval g50-candidate-board-fsm fq468-projection-tile-pin
                             fq468-g50-head-shell-clock-environment fq468-g50-head-source-contains-frame
                             fq468-g50-head-offer-environment fq468-g50-head-start-route-open
                             fq468-g50-head-datapath-live fq468-g50-head-datapath-can-start
                             fq468-g50-head-load-cursors))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-final-rms-capture-owns-all-256-physical-head-writes
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (captured (+ k (* 2 (len schedule))))
         (done (+ captured (* 2 wait)))
         (head (+ 2 done))
         (load (+ 4 head))
         (consumer (fq468-g50-terminal-head-consumer-view))
         (records (fq468-post-frame-input-records 512 load consumer outs)))
    (implies (and (natp k) (natp wait) (unsigned-byte-p 8 exponent)
                  (equal (fq468-final-rms-accepted-rows schedule) 256)
                  (fq468-g50-final-rms-capture-position 0 exponent k outs)
                  (fq468-g50-final-rms-capture-window schedule 0 frame exponent k envs outs)
                  (fq468-g50-final-rms-done-wait wait captured envs outs)
                  (fq468-g50-final-rms-done-clock t done envs outs)
                  (fq468-g50-head-start-clock-pair head envs outs)
                  (fq468-g50-head-load-clock-window 256 load envs outs))
             (and (fq468-g50-head-load-cursors 0 18 exponent load outs)
                  (fq468-g50-head-load-row-window 256 0 load frame envs outs)
                  (fq468-g50-head-load-cursors 256 20 exponent (+ 1024 load) outs)
                  (equal (len records) 256)
                  (equal records (fq468-post-frame-reference-records 256 0 frame exponent)))))
  :hints (("Goal"
           :use (fq468-g50-final-rms-capture-establishes-the-complete-head-source
                 (:instance fq468-head-start-pair-preserves-the-source-frame
                            (k (+ 2 k (* 2 (len schedule)) (* 2 wait))))
                 (:instance fq468-g50-head-load-derives-the-ordered-rows-from-one-retained-frame
                            (n 256) (row 0) (values frame)
                            (k (+ 6 k (* 2 (len schedule)) (* 2 wait))))
                 (:instance fq468-g50-head-load-from-row-zero-completes-256-ordered-writes
                            (values frame) (k (+ 6 k (* 2 (len schedule)) (* 2 wait)))))
           :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-projection-tile-pin
                               fq468-g50-final-rms-capture-position fq468-g50-final-rms-capture-window
                               fq468-g50-final-rms-done-wait fq468-g50-final-rms-done-clock
                               fq468-final-rms-accepted-rows len fq468-g50-head-start-clock-pair
                               fq468-g50-head-load-clock-window fq468-g50-head-load-row-window
                               fq468-g50-head-load-cursors fq468-g50-head-source-contains-frame
                               fq468-post-frame-input-records fq468-post-frame-reference-records)
           :do-not-induct t))
  :rule-classes nil)
