(in-package "SV")

(include-book "terminal-head-source-hold" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun-sk fq468-g50-head-source-contains-frame (values k outs)
  (forall (row)
    (implies (unsigned-byte-p 8 row)
             (let ((word (loghead 16 (nth row values))))
               (and (not (equal word 32768))
                    (equal (fq468-g50-head-source-cell row k outs) word)))))
  :rewrite :direct)

(in-theory (disable fq468-g50-head-source-contains-frame
                    fq468-g50-head-source-contains-frame-necc))

(defun fq468-g50-head-load-clock-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-g50-head-load-clock k envs outs)
         (fq468-g50-head-load-clock (+ 2 k) envs outs)
         (fq468-g50-head-load-clock-window (1- n) (+ 4 k) envs outs))))

(local
 (defthm fq468-head-source-cell-matches-the-physical-relay-cell
   (equal (fq468-projection-scratch-cell 256 row (fq468-g50-terminal-head-ram-view) k outs)
          (fq468-g50-head-source-cell row k outs))
   :hints (("Goal"
            :in-theory (e/d (fq468-g50-terminal-head-ram-view fq468-projection-scratch-cell
                             fq468-g50-head-source-cell fq468-projection-tile-pin)
                            (lhs-eval-zx nth))))))

(local
 (defthm fq468-head-source-frame-supplies-the-read-word
   (implies (and (unsigned-byte-p 8 row)
                 (fq468-g50-head-load-clock k envs outs)
                 (fq468-g50-head-load-clock (+ 2 k) envs outs)
                 (fq468-g50-head-source-contains-frame values k outs))
            (fq468-g50-head-load-row-inputs row k values envs outs))
   :hints (("Goal"
            :use (fq468-g50-head-source-contains-frame-necc
                  fq468-head-source-cell-matches-the-physical-relay-cell)
            :in-theory (e/d (fq468-g50-head-load-row-inputs)
                            (fq468-g50-head-load-clock fq468-g50-head-source-cell
                             fq468-g50-terminal-head-ram-view fq468-projection-scratch-cell
                             4vec-part-select nth loghead))))))

(defthm fq468-g50-head-source-frame-holds-outside-capture
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (shell (fq468-head-start-shell-fsm-output-map))
          (phase (fq468-projection-tile-pin 'phase-seen shell k outs)))
     (implies (and (fq468-g50-head-shell-clock-environment k envs outs)
                   (unsigned-byte-p 5 phase)
                   (not (equal phase 14))
                   (fq468-g50-head-source-contains-frame values k outs))
              (fq468-g50-head-source-contains-frame values (+ 2 k) outs)))
   :hints (("Goal"
            :expand ((fq468-g50-head-source-contains-frame
                      values (+ 2 k) (fsm-eval envs initst (g50-candidate-board-fsm))))
            :use ((:instance fq468-g50-head-source-contains-frame-necc
                             (outs (fsm-eval envs initst (g50-candidate-board-fsm)))
                             (row (fq468-g50-head-source-contains-frame-witness
                                   values (+ 2 k) (fsm-eval envs initst (g50-candidate-board-fsm)))))
                  (:instance fq468-g50-head-source-cell-retains-its-word-outside-capture
                             (row (fq468-g50-head-source-contains-frame-witness
                                   values (+ 2 k) (fsm-eval envs initst (g50-candidate-board-fsm))))))
            :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-projection-tile-pin
                                fq468-g50-head-source-cell fq468-g50-head-shell-clock-environment
                                loghead nth)
            :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq468-head-load-clock-preserves-the-source-frame
   (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
     (implies (and (fq468-g50-head-load-cursors row phase exponent k outs)
                   (fq468-g50-head-load-clock k envs outs)
                   (fq468-g50-head-source-contains-frame values k outs))
              (fq468-g50-head-source-contains-frame values (+ 2 k) outs)))
   :hints (("Goal"
            :use fq468-g50-head-source-frame-holds-outside-capture
            :in-theory (e/d (fq468-g50-head-load-clock fq468-g50-head-shell-live-clock
                             fq468-g50-head-load-cursors)
                            (fsm-eval g50-candidate-board-fsm fq468-projection-tile-pin
                             fq468-g50-head-shell-clock-environment))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-head-load-pair-keeps-the-source-and-fills-one-row
   (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
     (implies (and (unsigned-byte-p 8 row)
                   (fq468-g50-head-load-cursors row 18 exponent k outs)
                   (fq468-g50-head-load-clock k envs outs)
                   (fq468-g50-head-load-clock (+ 2 k) envs outs)
                   (fq468-g50-head-source-contains-frame values k outs))
              (and (fq468-g50-head-load-row-inputs row k values envs outs)
                   (fq468-g50-head-source-contains-frame values (+ 4 k) outs)
                   (fq468-g50-head-load-cursors (+ 1 row) (if (equal row 255) 20 18)
                                               exponent (+ 4 k) outs))))
   :hints (("Goal"
            :use (fq468-g50-head-load-read-prepares-the-owned-send
                  (:instance fq468-g50-head-load-send-retires-the-owned-word (k (+ 2 k)))
                  (:instance fq468-head-load-clock-preserves-the-source-frame (phase 18))
                  (:instance fq468-head-load-clock-preserves-the-source-frame (phase 19) (k (+ 2 k)))
                  (:instance fq468-g50-head-source-contains-frame-necc
                             (outs (fsm-eval envs initst (g50-candidate-board-fsm)))))
            :in-theory (e/d (unsigned-byte-p integer-range-p)
                            (fsm-eval g50-candidate-board-fsm fq468-g50-head-load-row-inputs
                             fq468-g50-head-load-clock fq468-g50-head-load-cursors
                             fq468-g50-head-source-cell fq468-g50-head-load-word
                             fq468-g50-head-relay-sample nth loghead 4vec-part-select))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defun fq468-head-load-source-induct (n row k)
   (if (zp n)
       (list row k)
     (fq468-head-load-source-induct (1- n) (+ 1 row) (+ 4 k)))))

(defthm fq468-g50-head-load-derives-the-ordered-rows-from-one-retained-frame
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
    (implies (and (natp n) (natp row) (natp k) (<= (+ row n) 256)
                  (fq468-g50-head-load-cursors row (if (equal row 256) 20 18) exponent k outs)
                  (fq468-g50-head-source-contains-frame values k outs)
                  (fq468-g50-head-load-clock-window n k envs outs))
             (and (fq468-g50-head-load-row-window n row k values envs outs)
                  (fq468-g50-head-source-contains-frame values (+ k (* 4 n)) outs))))
  :hints (("Goal"
           :induct (fq468-head-load-source-induct n row k)
           :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-g50-head-load-cursors
                               fq468-g50-head-load-clock
                               fq468-g50-head-load-row-inputs)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq468-head-load-pair-keeps-the-source-and-fills-one-row
           :in-theory (enable unsigned-byte-p integer-range-p)
           :do-not-induct t))
  :rule-classes nil)
