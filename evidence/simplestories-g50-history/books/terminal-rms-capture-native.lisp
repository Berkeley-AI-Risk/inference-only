(in-package "SV")

(include-book "terminal-rms-capture-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-relay-memory-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-publication-native-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-head-relay-native" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-g50-head-source-cell (row k outs)
  (4vec-part-select (* 16 (- 255 row)) 16
                    (fq468-projection-tile-pin 'memory-seen (fq468-head-relay-memory-fsm-output-map) k outs)))

(defund fq468-g50-final-rms-accepted-capture-sample (k envs outs)
  (let* ((rms (fq468-terminal-rms-capture-fsm-output-map))
         (row (fq468-projection-tile-pin 'row-seen rms k outs))
         (word (fq468-projection-tile-pin 'word-seen rms k outs))
         (exponent (fq468-projection-tile-pin 'exp-seen rms k outs))
         (stored (fq468-projection-tile-pin 'stored-seen rms k outs)))
    (and (fq468-g50-head-shell-live-clock k envs outs)
         (equal (fq468-projection-tile-pin 'phase-seen rms k outs) 14)
         (equal (fq468-projection-tile-pin 'valid-seen rms k outs) 1)
         (unsigned-byte-p 8 row) (unsigned-byte-p 16 word)
         (unsigned-byte-p 8 exponent) (unsigned-byte-p 8 stored)
         (equal (fq468-projection-tile-pin 'result-seen rms k outs) row)
         (equal (fq468-projection-tile-pin 'tail-seen rms k outs) (if (equal row 255) 1 0))
         (not (equal word 32768))
         (implies (not (equal row 0)) (equal exponent stored)))))

(defthm fq468-g50-final-rms-accepted-word-installs-in-the-head-source-ram
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (rms (fq468-terminal-rms-capture-fsm-output-map))
         (row (fq468-projection-tile-pin 'row-seen rms k outs))
         (word (fq468-projection-tile-pin 'word-seen rms k outs))
         (exponent (fq468-projection-tile-pin 'exp-seen rms k outs))
         (last (equal row 255))
         (next (+ 2 k)))
    (implies (fq468-g50-final-rms-accepted-capture-sample k envs outs)
             (and (equal (fq468-projection-tile-pin 'result-transfer rms k outs) 1)
                  (equal (fq468-g50-head-source-cell row next outs) word)
                  (equal (fq468-projection-tile-pin 'stored-seen rms next outs) exponent)
                  (equal (fq468-projection-tile-pin 'row-seen rms next outs) (if last 0 (+ 1 row)))
                  (equal (fq468-projection-tile-pin 'phase-seen rms next outs) (if last 15 14)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-final-rms-result-transfer-checks-and-advances-the-capture
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-g50-head-relay-stores-the-final-rms-result
                            (base-cycle k) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-g50-final-rms-accepted-capture-sample fq468-g50-head-shell-live-clock
                            fq468-g50-head-shell-clock-environment
                            fq468-g50-head-source-cell
                            fq468-projection-tile-pin)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr fix take
                            unsigned-byte-p integer-range-p 4vec-part-select
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-g50-head-source-retention-sample (row k envs outs)
  (let* ((ram (fq468-head-relay-memory-fsm-output-map))
         (write (fq468-projection-tile-pin 'write-seen ram k outs))
         (address (fq468-projection-tile-pin 'wr-seen ram k outs)))
    (and (fq468-g50-head-shell-clock-environment k envs outs)
         (unsigned-byte-p 1 write) (unsigned-byte-p 8 address)
         (or (equal write 0) (not (equal address row))))))

(defun fq468-g50-head-source-retention-samples (n row k envs outs)
  (if (zp n)
      t
    (and (fq468-g50-head-source-retention-sample row k envs outs)
         (fq468-g50-head-source-retention-samples (1- n) row (+ 2 k) envs outs))))

(local
 (defthm fq468-head-source-memory-rails-fit-the-physical-port
   (let ((memory (fq468-projection-tile-pin 'memory-seen (fq468-head-relay-memory-fsm-output-map) k outs)))
     (and (unsigned-byte-p 4096 (4vec->upper memory))
          (unsigned-byte-p 4096 (4vec->lower memory))))
   :hints (("Goal" :in-theory (enable fq468-projection-tile-pin lhs-eval-zx 4vec-concat 4vec-zero-ext)))
   :rule-classes nil))

(local
 (defthm fq468-head-source-reconstructs-the-exact-sampled-memory
   (equal (4vec (4vec->upper (lhs-eval-zx lhs env))
                (4vec->lower (lhs-eval-zx lhs env)))
          (lhs-eval-zx lhs env))
   :hints (("Goal" :use ((:instance 4vec-fix-is-4vec-of-fields (x (lhs-eval-zx lhs env))))
            :in-theory (disable 4vec-fix-is-4vec-of-fields)))))

(local
 (defthm fq468-head-source-known-cell-keeps-its-value-through-other-writes
   (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
     (implies (and (unsigned-byte-p 8 row) (integerp (fq468-g50-head-source-cell row k outs))
                   (fq468-g50-head-source-retention-sample row k envs outs))
              (equal (fq468-g50-head-source-cell row (+ 2 k) outs)
                     (fq468-g50-head-source-cell row k outs))))
   :hints (("Goal"
            :use ((:instance fq468-head-source-memory-rails-fit-the-physical-port
                             (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                  (:instance fq468-g50-head-relay-preserves-unselected-rms-cells
                             (base-cycle k) (base-cycle+2 (+ 2 k))
                             (hi (4vec->upper (fq468-projection-tile-pin 'memory-seen
                                  (fq468-head-relay-memory-fsm-output-map)
                                  k (fsm-eval envs initst (g50-candidate-board-fsm)))))
                             (lo (4vec->lower (fq468-projection-tile-pin 'memory-seen
                                  (fq468-head-relay-memory-fsm-output-map)
                                  k (fsm-eval envs initst (g50-candidate-board-fsm)))))))
            :in-theory (e/d (fq468-g50-head-source-retention-sample fq468-g50-head-shell-clock-environment
                             fq468-g50-head-source-cell fq468-projection-tile-pin)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx unsigned-byte-p
                             nth nthcdr fix take 4vec 4vec->upper 4vec->lower 4vec-part-select
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-head-source-retains-a-known-cell-through-its-physical-window
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
    (implies (and (natp n) (natp k) (unsigned-byte-p 8 row)
                  (integerp (fq468-g50-head-source-cell row k outs))
                  (fq468-g50-head-source-retention-samples n row k envs outs))
             (equal (fq468-g50-head-source-cell row (+ k (* 2 n)) outs)
                    (fq468-g50-head-source-cell row k outs))))
  :hints (("Goal" :induct (fq468-g50-head-source-retention-samples n row k envs
                                                                (fsm-eval envs initst (g50-candidate-board-fsm)))
           :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-g50-head-source-retention-sample
                               fq468-g50-head-source-cell unsigned-byte-p))
          ("Subgoal *1/2" :use fq468-head-source-known-cell-keeps-its-value-through-other-writes))
  :rule-classes nil)

(local
 (defthm fq468-head-source-physical-read-delivers-the-retained-word
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (ram (fq468-head-relay-memory-fsm-output-map))
          (row (fq468-projection-tile-pin 'row-seen ram k outs)))
     (implies (and (fq468-g50-head-shell-clock-environment k envs outs)
                   (equal (fq468-projection-tile-pin 'phase-seen ram k outs) 18)
                   (unsigned-byte-p 8 row) (integerp (fq468-g50-head-source-cell row k outs)))
              (equal (fq468-projection-tile-pin 'saved-seen ram (+ 2 k) outs)
                     (fq468-g50-head-source-cell row k outs))))
   :hints (("Goal"
            :use ((:instance fq468-head-source-memory-rails-fit-the-physical-port
                             (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                  (:instance fq468-g50-head-relay-reads-the-final-rms-cell
                             (base-cycle k) (base-cycle+2 (+ 2 k))
                             (hi (4vec->upper (fq468-projection-tile-pin 'memory-seen
                                  (fq468-head-relay-memory-fsm-output-map)
                                  k (fsm-eval envs initst (g50-candidate-board-fsm)))))
                             (lo (4vec->lower (fq468-projection-tile-pin 'memory-seen
                                  (fq468-head-relay-memory-fsm-output-map)
                                  k (fsm-eval envs initst (g50-candidate-board-fsm)))))))
            :in-theory (e/d (fq468-g50-head-shell-clock-environment fq468-g50-head-source-cell
                             fq468-projection-tile-pin)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx unsigned-byte-p
                             nth nthcdr fix take 4vec 4vec->upper 4vec->lower 4vec-part-select
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-head-reads-the-accepted-final-rms-word-after-retention
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (rms (fq468-terminal-rms-capture-fsm-output-map))
         (ram (fq468-head-relay-memory-fsm-output-map))
         (row (fq468-projection-tile-pin 'row-seen rms k outs))
         (word (fq468-projection-tile-pin 'word-seen rms k outs))
         (read (+ 2 k (* 2 n))))
    (implies (and (natp n) (natp k)
                  (fq468-g50-final-rms-accepted-capture-sample k envs outs)
                  (fq468-g50-head-source-retention-samples n row (+ 2 k) envs outs)
                  (fq468-g50-head-shell-clock-environment read envs outs)
                  (equal (fq468-projection-tile-pin 'phase-seen ram read outs) 18)
                  (equal (fq468-projection-tile-pin 'row-seen ram read outs) row))
             (equal (fq468-projection-tile-pin 'saved-seen ram (+ 2 read) outs) word)))
  :hints (("Goal"
           :use (fq468-g50-final-rms-accepted-word-installs-in-the-head-source-ram
                 (:instance fq468-g50-head-source-retains-a-known-cell-through-its-physical-window
                            (k (+ 2 k))
                            (row (fq468-projection-tile-pin 'row-seen (fq468-terminal-rms-capture-fsm-output-map)
                                   k (fsm-eval envs initst (g50-candidate-board-fsm)))))
                 (:instance fq468-head-source-physical-read-delivers-the-retained-word (k (+ 2 k (* 2 n)))))
           :in-theory (e/d (fq468-g50-final-rms-accepted-capture-sample)
                           (fsm-eval g50-candidate-board-fsm fq468-g50-head-source-cell
                            fq468-g50-head-source-retention-samples fq468-g50-head-shell-clock-environment
                            fq468-g50-head-shell-live-clock unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq468-head-source-read-opens-send-at-the-same-index
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (raw-ram (fq468-head-relay-memory-fsm-output-map))
          (shell (fq468-g50-terminal-head-shell-view))
          (ram (fq468-g50-terminal-head-ram-view))
          (row (fq468-projection-tile-pin 'row-seen raw-ram k outs)))
     (implies (and (fq468-g50-head-shell-live-clock k envs outs)
                   (equal (fq468-projection-tile-pin 'phase-seen raw-ram k outs) 18)
                   (unsigned-byte-p 8 row)
                   (unsigned-byte-p 8 (fq468-projection-tile-pin 'stored-exponent ram k outs)))
              (and (equal (fq468-projection-tile-pin 'phase shell (+ 2 k) outs) 19)
                   (equal (fq468-projection-tile-pin 'stream-index shell (+ 2 k) outs) row))))
   :hints (("Goal"
            :use ((:instance fq468-g50-head-relay-shell-read-opens-the-send-state
                             (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
            :in-theory (e/d (fq468-g50-head-shell-live-clock fq468-g50-head-shell-clock-environment
                             fq468-g50-terminal-head-shell-view fq468-g50-terminal-head-ram-view
                             fq468-projection-tile-pin)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr fix take
                             unsigned-byte-p lhprobe-constraintlist-overridemux-eval
                             svex-envlists-ovtestsimilar))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-head-ready-send-writes-its-registered-word-to-the-current-index
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (shell (fq468-g50-terminal-head-shell-view))
          (ram (fq468-g50-terminal-head-ram-view))
          (consumer (fq468-g50-terminal-head-consumer-view)))
     (implies (and (fq468-g50-head-relay-sample values exponent k envs outs)
                   (equal (fq468-projection-tile-pin 'phase shell k outs) 19)
                   (equal (fq468-projection-tile-pin 'input-ready consumer k outs) 1))
              (and (equal (fq468-projection-tile-pin 'capture consumer k outs) 1)
                   (equal (fq468-projection-tile-pin 'input-row consumer k outs)
                          (fq468-projection-tile-pin 'stream-index shell k outs))
                   (equal (fq468-projection-tile-pin 'input-word consumer k outs)
                          (fq468-projection-tile-pin 'read-word ram k outs)))))
   :hints (("Goal"
            :use fq468-g50-head-relay-send-establishes-the-physical-frame-clock
            :in-theory (e/d (fq468-terminal-relay-clock fq468-post-frame-input-take)
                            (fsm-eval g50-candidate-board-fsm fq468-g50-head-relay-sample
                             fq468-projection-scratch-cell))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-head-ram-and-relay-observe-the-same-registered-read
   (equal (fq468-projection-tile-pin 'saved-seen (fq468-head-relay-memory-fsm-output-map) k outs)
          (fq468-projection-tile-pin 'read-word (fq468-g50-terminal-head-ram-view) k outs))
   :hints (("Goal" :in-theory (e/d (fq468-g50-terminal-head-ram-view fq468-projection-tile-pin)
                                 (lhs-eval-zx))))
   :rule-classes nil))

(defthm fq468-g50-head-activation-write-uses-the-retained-final-rms-result
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (rms (fq468-terminal-rms-capture-fsm-output-map))
         (raw-ram (fq468-head-relay-memory-fsm-output-map))
         (shell (fq468-g50-terminal-head-shell-view))
         (ram (fq468-g50-terminal-head-ram-view))
         (consumer (fq468-g50-terminal-head-consumer-view))
         (row (fq468-projection-tile-pin 'row-seen rms k outs))
         (word (fq468-projection-tile-pin 'word-seen rms k outs))
         (read (+ 2 k (* 2 n)))
         (send (+ 2 read)))
    (implies (and (natp n) (natp k)
                  (fq468-g50-final-rms-accepted-capture-sample k envs outs)
                  (fq468-g50-head-source-retention-samples n row (+ 2 k) envs outs)
                  (fq468-g50-head-shell-live-clock read envs outs)
                  (equal (fq468-projection-tile-pin 'phase-seen raw-ram read outs) 18)
                  (equal (fq468-projection-tile-pin 'row-seen raw-ram read outs) row)
                  (unsigned-byte-p 8 (fq468-projection-tile-pin 'stored-exponent ram read outs))
                  (fq468-g50-head-relay-sample values exponent send envs outs)
                  (equal (fq468-projection-tile-pin 'input-ready consumer send outs) 1))
             (and (equal (fq468-projection-tile-pin 'phase shell send outs) 19)
                  (equal (fq468-projection-tile-pin 'capture consumer send outs) 1)
                  (equal (fq468-projection-tile-pin 'input-row consumer send outs) row)
                  (equal (fq468-projection-tile-pin 'input-word consumer send outs) word))))
  :hints (("Goal"
           :use (fq468-g50-head-reads-the-accepted-final-rms-word-after-retention
                 (:instance fq468-head-source-read-opens-send-at-the-same-index (k (+ 2 k (* 2 n))))
                 (:instance fq468-head-ready-send-writes-its-registered-word-to-the-current-index
                            (k (+ 4 k (* 2 n))))
                 (:instance fq468-head-ram-and-relay-observe-the-same-registered-read
                            (k (+ 4 k (* 2 n))) (outs (fsm-eval envs initst (g50-candidate-board-fsm)))))
           :in-theory (e/d (fq468-g50-final-rms-accepted-capture-sample fq468-g50-head-shell-live-clock)
                           (fsm-eval g50-candidate-board-fsm fq468-g50-head-shell-clock-environment
                            fq468-g50-head-relay-sample fq468-g50-head-source-retention-samples
                            unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)
