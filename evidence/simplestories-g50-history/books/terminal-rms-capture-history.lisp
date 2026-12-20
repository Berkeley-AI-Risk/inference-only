(in-package "SV")

(include-book "terminal-rms-capture-stall-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-g50-final-rms-capture-pin (pin k outs)
  (fq468-projection-tile-pin pin (fq468-terminal-rms-capture-fsm-output-map) k outs))

(defund fq468-g50-final-rms-capture-position (row exponent k outs)
  (let ((stored (fq468-g50-final-rms-capture-pin 'stored-seen k outs)))
    (and (equal (fq468-g50-final-rms-capture-pin 'phase-seen k outs) (if (equal row 256) 15 14))
         (equal (fq468-g50-final-rms-capture-pin 'row-seen k outs) (if (equal row 256) 0 row))
         (unsigned-byte-p 8 stored)
         (implies (posp row) (equal stored exponent)))))

(defund fq468-g50-final-rms-result-clock (take row frame exponent k envs outs)
  (and (booleanp take)
       (fq468-g50-head-shell-live-clock k envs outs)
       (equal (fq468-g50-final-rms-capture-pin 'valid-seen k outs) (if take 1 0))
       (implies take
                (let ((word (loghead 16 (nth row frame))))
                  (and (equal (fq468-g50-final-rms-capture-pin 'result-seen k outs) row)
                       (equal (fq468-g50-final-rms-capture-pin 'tail-seen k outs) (if (equal row 255) 1 0))
                       (equal (fq468-g50-final-rms-capture-pin 'word-seen k outs) word)
                       (equal (fq468-g50-final-rms-capture-pin 'exp-seen k outs) exponent)
                       (not (equal word 32768)))))))

(defun fq468-g50-final-rms-capture-window (schedule row frame exponent k envs outs)
  (if (atom schedule)
      t
    (and (< row 256)
         (fq468-g50-final-rms-result-clock (car schedule) row frame exponent k envs outs)
         (fq468-g50-final-rms-capture-window (cdr schedule)
                                           (+ row (if (car schedule) 1 0))
                                           frame exponent (+ 2 k) envs outs))))

(defun fq468-final-rms-accepted-rows (schedule)
  (if (atom schedule)
      0
    (+ (if (car schedule) 1 0) (fq468-final-rms-accepted-rows (cdr schedule)))))

(local
 (defthm fq468-head-source-observes-the-capture-bus
   (let ((ram (fq468-head-relay-memory-fsm-output-map)))
     (and (equal (fq468-projection-tile-pin 'write-seen ram k outs)
                 (fq468-g50-final-rms-capture-pin 'result-transfer k outs))
          (equal (fq468-projection-tile-pin 'wr-seen ram k outs)
                 (fq468-g50-final-rms-capture-pin 'result-seen k outs))))
   :hints (("Goal" :in-theory (e/d (fq468-g50-final-rms-capture-pin fq468-projection-tile-pin)
                                  (lhs-eval-zx nth))))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-live-capture-retires-the-model-word
   (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
     (implies (and (natp row) (< row 256) (unsigned-byte-p 8 exponent)
                   (fq468-g50-final-rms-capture-position row exponent k outs)
                   (fq468-g50-final-rms-result-clock t row frame exponent k envs outs))
              (and (fq468-g50-final-rms-capture-position (+ 1 row) exponent (+ 2 k) outs)
                   (equal (fq468-g50-head-source-cell row (+ 2 k) outs) (loghead 16 (nth row frame)))
                   (equal (fq468-g50-final-rms-capture-pin 'result-transfer k outs) 1))))
   :hints (("Goal"
            :use (fq468-g50-final-rms-accepted-word-installs-in-the-head-source-ram)
            :in-theory (e/d (fq468-g50-final-rms-result-clock
                             fq468-g50-final-rms-capture-position fq468-g50-final-rms-capture-pin
                             fq468-g50-final-rms-accepted-capture-sample)
                            (fsm-eval g50-candidate-board-fsm fq468-g50-head-source-cell
                             fq468-projection-tile-pin nth))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-live-capture-stalls-at-the-same-row
   (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
     (implies (and (natp row) (< row 256)
                   (fq468-g50-final-rms-capture-position row exponent k outs)
                   (fq468-g50-final-rms-result-clock nil row frame exponent k envs outs))
              (and (fq468-g50-final-rms-capture-position row exponent (+ 2 k) outs)
                   (equal (fq468-g50-final-rms-capture-pin 'result-transfer k outs) 0))))
   :hints (("Goal"
            :use ((:instance fq468-g50-final-rms-capture-stall-holds-cursor-and-exponent
                             (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
            :in-theory (e/d (fq468-g50-final-rms-result-clock
                             fq468-g50-final-rms-capture-position fq468-g50-final-rms-capture-pin
                             fq468-g50-head-shell-live-clock fq468-g50-head-shell-clock-environment
                             fq468-projection-tile-pin)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take fix
                             svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-head-source-stall-rails-fit-the-ram
   (let ((memory (fq468-projection-tile-pin 'memory-seen (fq468-head-relay-memory-fsm-output-map) k outs)))
     (and (unsigned-byte-p 4096 (4vec->upper memory))
          (unsigned-byte-p 4096 (4vec->lower memory))))
   :hints (("Goal" :in-theory (enable fq468-projection-tile-pin lhs-eval-zx 4vec-concat 4vec-zero-ext)))
   :rule-classes nil))

(local
 (defthm fq468-head-source-stall-memory-is-its-sampled-rails
   (equal (4vec (4vec->upper (lhs-eval-zx lhs env))
                (4vec->lower (lhs-eval-zx lhs env)))
          (lhs-eval-zx lhs env))
   :hints (("Goal" :use ((:instance 4vec-fix-is-4vec-of-fields (x (lhs-eval-zx lhs env))))
            :in-theory (disable 4vec-fix-is-4vec-of-fields)))))

(local
 (defthm fq468-qualified-closed-head-source-preserves-a-known-word
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (ram (fq468-head-relay-memory-fsm-output-map))
          (word (fq468-g50-head-source-cell column k outs)))
     (implies (and (unsigned-byte-p 8 column) (integerp word)
                   (fq468-g50-head-shell-clock-environment k envs outs)
                   (equal (fq468-projection-tile-pin 'write-seen ram k outs) 0))
              (equal (fq468-g50-head-source-cell column (+ 2 k) outs) word)))
   :hints (("Goal"
            :use ((:instance fq468-head-source-stall-rails-fit-the-ram
                             (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                  (:instance fq468-g50-head-source-holds-without-a-result-transfer
                             (base-cycle k) (base-cycle+2 (+ 2 k)) (row column)
                             (hi (4vec->upper (fq468-projection-tile-pin 'memory-seen
                                  (fq468-head-relay-memory-fsm-output-map) k (fsm-eval envs initst (g50-candidate-board-fsm)))))
                             (lo (4vec->lower (fq468-projection-tile-pin 'memory-seen
                                  (fq468-head-relay-memory-fsm-output-map) k (fsm-eval envs initst (g50-candidate-board-fsm)))))))
            :in-theory (e/d (fq468-g50-head-shell-clock-environment
                             fq468-g50-head-source-cell fq468-projection-tile-pin)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx unsigned-byte-p
                             nth nthcdr fix take 4vec 4vec->upper 4vec->lower 4vec-part-select
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-capture-step-keeps-an-earlier-word
   (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
     (implies (and (natp k) (natp column) (natp row) (< column row) (< row 256)
                   (unsigned-byte-p 8 exponent)
                   (integerp (fq468-g50-head-source-cell column k outs))
                   (fq468-g50-final-rms-capture-position row exponent k outs)
                   (fq468-g50-final-rms-result-clock take row frame exponent k envs outs))
              (equal (fq468-g50-head-source-cell column (+ 2 k) outs)
                     (fq468-g50-head-source-cell column k outs))))
   :hints (("Goal"
            :cases (take)
            :use (fq468-qualified-closed-head-source-preserves-a-known-word
                  fq468-final-rms-live-capture-retires-the-model-word
                  fq468-final-rms-live-capture-stalls-at-the-same-row
                  (:instance fq468-head-source-observes-the-capture-bus (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                  (:instance fq468-g50-head-source-retains-a-known-cell-through-its-physical-window
                             (n 1) (row column)))
            :in-theory (e/d (fq468-g50-final-rms-result-clock
                             fq468-g50-head-source-retention-samples fq468-g50-head-source-retention-sample
                             fq468-g50-head-shell-live-clock)
                            (fsm-eval g50-candidate-board-fsm fq468-g50-final-rms-capture-pin
                             fq468-g50-head-shell-clock-environment fq468-g50-final-rms-capture-position
                             fq468-g50-head-source-cell fq468-projection-tile-pin loghead nth
                             (:e fq468-head-relay-memory-fsm-output-map)
                             (:e fq468-head-shell-clock-fsm-output-map)))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-one-clock-extends-the-captured-prefix
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (next (+ row (if take 1 0)))
          (word (loghead 16 (nth column frame))))
     (implies (and (natp k) (natp row) (< row 256) (natp column) (unsigned-byte-p 8 exponent)
                   (fq468-g50-final-rms-capture-position row exponent k outs)
                   (fq468-g50-final-rms-result-clock take row frame exponent k envs outs)
                   (implies (< column row)
                            (equal (fq468-g50-head-source-cell column k outs) word)))
              (and (fq468-g50-final-rms-capture-position next exponent (+ 2 k) outs)
                   (implies (< column next)
                            (equal (fq468-g50-head-source-cell column (+ 2 k) outs) word)))))
   :hints (("Goal"
            :cases (take)
            :use (fq468-capture-step-keeps-an-earlier-word
                  fq468-final-rms-live-capture-retires-the-model-word
                  fq468-final-rms-live-capture-stalls-at-the-same-row)
            :in-theory (e/d (fq468-g50-final-rms-result-clock)
                            (fsm-eval g50-candidate-board-fsm fq468-g50-final-rms-capture-pin
                             fq468-g50-final-rms-capture-position fq468-g50-head-source-cell nth))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defun fq468-final-rms-capture-induct (schedule row k)
   (if (atom schedule)
       (list row k)
     (fq468-final-rms-capture-induct (cdr schedule) (+ row (if (car schedule) 1 0)) (+ 2 k)))))

(defthm fq468-g50-final-rms-capture-advances-and-preserves-every-completed-row
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (next (+ row (fq468-final-rms-accepted-rows schedule)))
         (end (+ k (* 2 (len schedule))))
         (word (loghead 16 (nth column frame))))
    (implies (and (natp row) (<= next 256) (natp k) (natp column) (unsigned-byte-p 8 exponent)
                  (fq468-g50-final-rms-capture-position row exponent k outs)
                  (fq468-g50-final-rms-capture-window schedule row frame exponent k envs outs)
                  (implies (< column row)
                           (equal (fq468-g50-head-source-cell column k outs) word)))
             (and (fq468-g50-final-rms-capture-position next exponent end outs)
                  (implies (< column next)
                           (equal (fq468-g50-head-source-cell column end outs) word)))))
  :hints (("Goal"
           :induct (fq468-final-rms-capture-induct schedule row k)
           :in-theory (disable fq468-g50-final-rms-capture-position
                               fq468-g50-final-rms-result-clock fq468-g50-head-source-cell nth loghead)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-final-rms-one-clock-extends-the-captured-prefix (take (car schedule))))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-g50-final-rms-done-clock (ready k envs outs)
  (and (fq468-g50-head-shell-live-clock k envs outs)
       (equal (fq468-g50-final-rms-capture-pin 'done-seen k outs) (if ready 1 0))))

(defun fq468-g50-final-rms-done-wait (n k envs outs)
  (if (zp n)
      t
    (and (fq468-g50-final-rms-done-clock nil k envs outs)
         (fq468-g50-final-rms-done-wait (1- n) (+ 2 k) envs outs))))

(local
 (defthm fq468-final-rms-done-and-source-observe-the-same-phase
   (equal (fq468-projection-tile-pin 'phase-seen (fq468-head-relay-memory-fsm-output-map) k outs)
          (fq468-g50-final-rms-capture-pin 'phase-seen k outs))
   :hints (("Goal" :in-theory (e/d (fq468-g50-final-rms-capture-pin fq468-projection-tile-pin)
                                  (lhs-eval-zx nth))))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-done-edge-holds-the-source-and-exponent
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (word (fq468-g50-head-source-cell column k outs)))
     (implies (and (natp k) (unsigned-byte-p 8 column) (integerp word)
                   (equal (fq468-g50-final-rms-capture-pin 'phase-seen k outs) 15)
                   (equal (fq468-g50-final-rms-capture-pin 'stored-seen k outs) exponent)
                   (unsigned-byte-p 8 exponent)
                   (fq468-g50-final-rms-done-clock ready k envs outs))
              (and (equal (fq468-g50-final-rms-capture-pin 'done-transfer k outs) (if ready 1 0))
                   (equal (fq468-g50-final-rms-capture-pin 'phase-seen (+ 2 k) outs) (if ready 16 15))
                   (equal (fq468-g50-final-rms-capture-pin 'stored-seen (+ 2 k) outs) exponent)
                   (equal (fq468-g50-head-source-cell column (+ 2 k) outs) word))))
   :hints (("Goal"
            :use ((:instance fq468-g50-final-rms-done-releases-the-retained-frame-to-head-start
                             (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                  (:instance fq468-final-rms-done-and-source-observe-the-same-phase
                             (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                  (:instance fq468-g50-head-relay-closes-writes-outside-final-rms-results (base-cycle k))
                  fq468-qualified-closed-head-source-preserves-a-known-word)
            :in-theory (e/d (fq468-g50-final-rms-done-clock fq468-g50-head-shell-live-clock
                             fq468-g50-head-shell-clock-environment fq468-g50-final-rms-capture-pin
                             fq468-projection-tile-pin)
                            (fsm-eval g50-candidate-board-fsm fq468-g50-head-source-cell lhs-eval-zx
                             nth nthcdr take fix svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-done-wait-retains-a-completed-word
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (end (+ k (* 2 n)))
          (word (fq468-g50-head-source-cell column k outs)))
     (implies (and (natp n) (natp k) (unsigned-byte-p 8 column) (integerp word)
                   (equal (fq468-g50-final-rms-capture-pin 'phase-seen k outs) 15)
                   (equal (fq468-g50-final-rms-capture-pin 'stored-seen k outs) exponent)
                   (unsigned-byte-p 8 exponent)
                   (fq468-g50-final-rms-done-wait n k envs outs))
              (and (equal (fq468-g50-final-rms-capture-pin 'phase-seen end outs) 15)
                   (equal (fq468-g50-final-rms-capture-pin 'stored-seen end outs) exponent)
                   (equal (fq468-g50-head-source-cell column end outs) word))))
   :hints (("Goal"
            :induct (fq468-g50-final-rms-done-wait n k envs (fsm-eval envs initst (g50-candidate-board-fsm)))
            :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-g50-final-rms-done-clock
                                fq468-g50-final-rms-capture-pin fq468-g50-head-source-cell)
            :do-not '(generalize eliminate-destructors))
           ("Subgoal *1/2"
            :use ((:instance fq468-final-rms-done-edge-holds-the-source-and-exponent (ready nil)))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-final-rms-complete-frame-reaches-head-start-after-done
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (captured (+ k (* 2 (len schedule))))
         (done (+ captured (* 2 wait)))
         (next (+ 2 done)))
    (implies (and (natp k) (natp wait) (unsigned-byte-p 8 column) (unsigned-byte-p 8 exponent)
                  (equal (fq468-final-rms-accepted-rows schedule) 256)
                  (fq468-g50-final-rms-capture-position 0 exponent k outs)
                  (fq468-g50-final-rms-capture-window schedule 0 frame exponent k envs outs)
                  (fq468-g50-final-rms-done-wait wait captured envs outs)
                  (fq468-g50-final-rms-done-clock t done envs outs))
             (and (equal (fq468-g50-final-rms-capture-pin 'phase-seen next outs) 16)
                  (equal (fq468-g50-final-rms-capture-pin 'stored-seen next outs) exponent)
                  (equal (fq468-g50-head-source-cell column next outs)
                         (loghead 16 (nth column frame))))))
  :hints (("Goal"
           :use ((:instance fq468-g50-final-rms-capture-advances-and-preserves-every-completed-row (row 0))
                 (:instance fq468-final-rms-done-wait-retains-a-completed-word
                            (n wait) (k (+ k (* 2 (len schedule)))))
                 (:instance fq468-final-rms-done-edge-holds-the-source-and-exponent
                            (ready t) (k (+ k (* 2 (len schedule)) (* 2 wait)))))
           :in-theory (e/d (fq468-g50-final-rms-capture-position)
                           (fsm-eval g50-candidate-board-fsm fq468-g50-final-rms-done-clock
                            fq468-g50-final-rms-done-wait fq468-final-rms-accepted-rows
                            fq468-g50-final-rms-capture-window fq468-g50-final-rms-capture-pin
                            fq468-g50-head-source-cell loghead nth len))
           :do-not-induct t))
  :rule-classes nil)
