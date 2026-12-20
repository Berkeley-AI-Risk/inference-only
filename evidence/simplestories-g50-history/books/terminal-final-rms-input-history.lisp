(in-package "SV")

(include-book "terminal-final-rms-memory" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-g50-final-rms-input-position (row send k outs)
  (let* ((edge (fq468-final-rms-input-edge-fsm-output-map))
         (complete (equal row 256)))
    (and (equal (fq468-projection-tile-pin 'shell-seen edge k outs)
                (cond (complete 14) (send 13) (t 12)))
         (equal (fq468-projection-tile-pin 'phase-seen edge k outs) (if complete 2 1))
         (equal (fq468-projection-tile-pin 'srow-seen edge k outs) (if complete 0 row))
         (equal (fq468-projection-tile-pin 'row-seen edge k outs) (if complete 255 row))
         (equal (fq468-projection-tile-pin 'elapsed-seen edge k outs) (+ (* 2 row) (if send 1 0))))))

(defund fq468-g50-final-rms-input-pair-clocks (k envs outs)
  (and (fq468-g50-final-rms-input-live k envs outs)
       (fq468-g50-final-rms-input-live (+ 2 k) envs outs)
       (fq468-g50-final-rms-relay-clock k envs outs)
       (fq468-g50-final-rms-relay-clock (+ 2 k) envs outs)))

(defun fq468-g50-final-rms-input-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-g50-final-rms-input-pair-clocks k envs outs)
         (fq468-g50-final-rms-input-window (1- n) (+ 4 k) envs outs))))

(defun fq468-g50-layer-five-resident-frame (n k frame outs)
  (if (zp n)
      t
    (let* ((row (1- n))
           (word (loghead 16 (nth row frame))))
      (and (not (equal word 32768))
           (equal (fq468-g50-layer-five-cell row k outs) word)
           (fq468-g50-layer-five-resident-frame row k frame outs)))))

(defun fq468-g50-final-rms-vector-frame (n k frame outs)
  (if (zp n)
      t
    (let ((row (1- n)))
      (and (equal (fq468-g50-final-rms-vector-cell row k outs) (loghead 16 (nth row frame)))
           (fq468-g50-final-rms-vector-frame row k frame outs)))))

(local
 (defthm fq468-final-rms-relay-and-vector-observe-the-input-cursors
   (let ((edge (fq468-final-rms-input-edge-fsm-output-map))
         (relay (fq468-final-rms-relay-memory-fsm-output-map))
         (vector (fq468-final-rms-vector-ram-fsm-output-map)))
     (and (equal (fq468-projection-tile-pin 'phase-seen relay k outs)
                 (fq468-projection-tile-pin 'shell-seen edge k outs))
          (equal (fq468-projection-tile-pin 'row-seen relay k outs)
                 (fq468-projection-tile-pin 'srow-seen edge k outs))
          (equal (fq468-projection-tile-pin 'saved-seen relay k outs)
                 (fq468-projection-tile-pin 'word-seen edge k outs))
          (equal (fq468-projection-tile-pin 'row-seen vector k outs)
                 (fq468-projection-tile-pin 'srow-seen edge k outs))
          (equal (fq468-projection-tile-pin 'write-seen vector k outs)
                 (fq468-projection-tile-pin 'write edge k outs))))
   :hints (("Goal" :in-theory (e/d (fq468-projection-tile-pin) (lhs-eval-zx nth))))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-input-live-qualifies-the-vector-clock
   (implies (fq468-g50-final-rms-input-live k envs outs)
            (and (natp k) (fq468-g50-final-rms-vector-clock k envs outs)))
   :hints (("Goal" :in-theory (e/d (fq468-g50-final-rms-input-live fq468-g50-final-rms-vector-clock)
                                  (fq468-projection-tile-pin nthcdr take
                                   lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))))
   :rule-classes nil))

(local
 (defthm fq468-layer-five-frame-selects-a-known-legal-word
   (implies (and (natp row) (< row n) (integerp n)
                 (fq468-g50-layer-five-resident-frame n k frame outs))
            (and (equal (fq468-g50-layer-five-cell row k outs) (loghead 16 (nth row frame)))
                 (not (equal (loghead 16 (nth row frame)) 32768))))
   :hints (("Goal" :induct (fq468-g50-layer-five-resident-frame n k frame outs)
            :in-theory (disable fq468-g50-layer-five-cell loghead nth)
            :do-not '(generalize eliminate-destructors)))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-input-read-controls-the-next-send
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (vector (fq468-final-rms-vector-ram-fsm-output-map)))
     (implies (and (unsigned-byte-p 8 row)
                   (fq468-g50-final-rms-input-position row nil k outs)
                   (fq468-g50-final-rms-input-live k envs outs))
              (and (fq468-g50-final-rms-input-position row t (+ 2 k) outs)
                   (equal (fq468-projection-tile-pin 'write-seen vector k outs) 0))))
   :hints (("Goal"
            :use ((:instance fq468-g50-final-rms-read-holds-the-child-ingress-cursor
                             (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                  (:instance fq468-final-rms-relay-and-vector-observe-the-input-cursors
                             (outs (fsm-eval envs initst (g50-candidate-board-fsm)))))
            :in-theory (e/d (fq468-g50-final-rms-input-position fq468-g50-final-rms-input-live
                             fq468-projection-tile-pin unsigned-byte-p integer-range-p)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take fix
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-input-send-controls-the-next-position
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (edge (fq468-final-rms-input-edge-fsm-output-map))
          (vector (fq468-final-rms-vector-ram-fsm-output-map))
          (word (fq468-projection-tile-pin 'word-seen edge k outs)))
     (implies (and (unsigned-byte-p 8 row) (unsigned-byte-p 16 word) (not (equal word 32768))
                   (fq468-g50-final-rms-input-position row t k outs)
                   (fq468-g50-final-rms-input-live k envs outs))
              (and (fq468-g50-final-rms-input-position (+ 1 row) nil (+ 2 k) outs)
                   (equal (fq468-projection-tile-pin 'write-seen vector k outs) 1)
                   (equal (fq468-projection-tile-pin 'row-seen vector k outs) row)
                   (equal (fq468-g50-final-rms-vector-cell row (+ 2 k) outs) word))))
   :hints (("Goal"
            :use ((:instance fq468-g50-final-rms-send-writes-the-selected-layer-five-word
                             (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                  fq468-g50-final-rms-send-installs-the-registered-layer-five-word
                  (:instance fq468-final-rms-relay-and-vector-observe-the-input-cursors
                             (outs (fsm-eval envs initst (g50-candidate-board-fsm)))))
            :in-theory (e/d (fq468-g50-final-rms-input-position fq468-g50-final-rms-input-live
                             fq468-projection-tile-pin unsigned-byte-p integer-range-p)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take fix
                             fq468-g50-final-rms-vector-cell
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-input-read-registers-its-layer-five-word
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (edge (fq468-final-rms-input-edge-fsm-output-map))
          (word (fq468-g50-layer-five-cell row k outs)))
     (implies (and (unsigned-byte-p 8 row) (integerp word)
                   (fq468-g50-final-rms-input-position row nil k outs)
                   (fq468-g50-final-rms-relay-clock k envs outs))
              (equal (fq468-projection-tile-pin 'word-seen edge (+ 2 k) outs) word)))
   :hints (("Goal"
            :use (fq468-g50-final-rms-relay-register-reads-the-physical-layer-five-cell
                  (:instance fq468-final-rms-relay-and-vector-observe-the-input-cursors
                             (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                  (:instance fq468-final-rms-relay-and-vector-observe-the-input-cursors
                             (k (+ 2 k)) (outs (fsm-eval envs initst (g50-candidate-board-fsm)))))
            :in-theory (e/d (fq468-g50-final-rms-input-position)
                            (fsm-eval g50-candidate-board-fsm fq468-g50-layer-five-cell
                             fq468-projection-tile-pin fq468-g50-final-rms-relay-clock))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-layer-five-frame-survives-a-closed-source-clock
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (relay (fq468-final-rms-relay-memory-fsm-output-map))
          (phase (fq468-projection-tile-pin 'phase-seen relay k outs)))
     (implies (and (natp n) (<= n 256)
                   (fq468-g50-layer-five-resident-frame n k frame outs)
                   (fq468-g50-final-rms-relay-clock k envs outs)
                   (unsigned-byte-p 5 phase) (not (equal phase 8)))
              (fq468-g50-layer-five-resident-frame n (+ 2 k) frame outs)))
   :hints (("Goal"
            :induct (fq468-g50-layer-five-resident-frame n k frame
                                                        (fsm-eval envs initst (g50-candidate-board-fsm)))
            :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-projection-tile-pin
                                fq468-g50-layer-five-cell fq468-g50-final-rms-relay-clock nth loghead)
            :do-not '(generalize eliminate-destructors))
           ("Subgoal *1/2"
            :use ((:instance fq468-g50-layer-five-cell-holds-outside-layer-capture (watched (1- n))))
            :in-theory (enable unsigned-byte-p integer-range-p)
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-final-rms-input-pair-captures-the-owned-layer-five-row
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (vector (fq468-final-rms-vector-ram-fsm-output-map))
         (word (loghead 16 (nth row frame))))
    (implies (and (unsigned-byte-p 8 row)
                  (fq468-g50-final-rms-input-position row nil k outs)
                  (fq468-g50-final-rms-input-pair-clocks k envs outs)
                  (fq468-g50-layer-five-resident-frame 256 k frame outs))
             (and (fq468-g50-final-rms-input-position (+ 1 row) nil (+ 4 k) outs)
                  (fq468-g50-layer-five-resident-frame 256 (+ 4 k) frame outs)
                  (equal (fq468-projection-tile-pin 'write-seen vector k outs) 0)
                  (equal (fq468-projection-tile-pin 'write-seen vector (+ 2 k) outs) 1)
                  (equal (fq468-projection-tile-pin 'row-seen vector (+ 2 k) outs) row)
                  (equal (fq468-g50-final-rms-vector-cell row (+ 4 k) outs) word))))
  :hints (("Goal"
           :use ((:instance fq468-layer-five-frame-selects-a-known-legal-word
                            (n 256) (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 fq468-final-rms-input-read-controls-the-next-send
                 fq468-final-rms-input-read-registers-its-layer-five-word
                 (:instance fq468-final-rms-input-send-controls-the-next-position (k (+ 2 k)))
                 (:instance fq468-layer-five-frame-survives-a-closed-source-clock (n 256))
                 (:instance fq468-layer-five-frame-survives-a-closed-source-clock (n 256) (k (+ 2 k)))
                 (:instance fq468-final-rms-relay-and-vector-observe-the-input-cursors
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-final-rms-relay-and-vector-observe-the-input-cursors
                            (k (+ 2 k)) (outs (fsm-eval envs initst (g50-candidate-board-fsm)))))
           :in-theory (e/d (fq468-g50-final-rms-input-pair-clocks fq468-g50-final-rms-input-position)
                           (fsm-eval g50-candidate-board-fsm fq468-g50-final-rms-input-live
                            fq468-g50-final-rms-relay-clock fq468-projection-tile-pin
                            fq468-g50-layer-five-resident-frame fq468-g50-layer-five-cell
                            fq468-g50-final-rms-vector-cell loghead nth
                            (:e fq468-final-rms-input-edge-fsm-output-map)
                            (:e fq468-final-rms-relay-memory-fsm-output-map)
                            (:e fq468-final-rms-vector-ram-fsm-output-map)))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq468-final-rms-pair-retains-earlier-vector-words
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (vector (fq468-final-rms-vector-ram-fsm-output-map)))
     (implies (and (natp n) (<= n row) (unsigned-byte-p 8 row)
                   (fq468-g50-final-rms-vector-frame n k frame outs)
                   (fq468-g50-final-rms-vector-clock k envs outs)
                   (fq468-g50-final-rms-vector-clock (+ 2 k) envs outs)
                   (equal (fq468-projection-tile-pin 'write-seen vector k outs) 0)
                   (equal (fq468-projection-tile-pin 'write-seen vector (+ 2 k) outs) 1)
                   (equal (fq468-projection-tile-pin 'row-seen vector (+ 2 k) outs) row))
              (fq468-g50-final-rms-vector-frame n (+ 4 k) frame outs)))
   :hints (("Goal"
            :induct (fq468-g50-final-rms-vector-frame n k frame
                                                      (fsm-eval envs initst (g50-candidate-board-fsm)))
            :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-projection-tile-pin
                                fq468-g50-final-rms-vector-cell fq468-g50-final-rms-vector-clock nth loghead
                                (:e fq468-final-rms-vector-ram-fsm-output-map))
            :do-not '(generalize eliminate-destructors))
           ("Subgoal *1/2"
            :use ((:instance fq468-g50-final-rms-vector-cell-holds-through-an-unselected-clock (watched (1- n)))
                  (:instance fq468-g50-final-rms-vector-cell-holds-through-an-unselected-clock
                             (watched (1- n)) (k (+ 2 k))))
            :in-theory (enable unsigned-byte-p integer-range-p)
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-input-pair-extends-the-resident-vector
   (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
     (implies (and (unsigned-byte-p 8 row)
                   (fq468-g50-final-rms-input-position row nil k outs)
                   (fq468-g50-final-rms-input-pair-clocks k envs outs)
                   (fq468-g50-layer-five-resident-frame 256 k frame outs)
                   (fq468-g50-final-rms-vector-frame row k frame outs))
              (and (fq468-g50-final-rms-input-position (+ 1 row) nil (+ 4 k) outs)
                   (fq468-g50-layer-five-resident-frame 256 (+ 4 k) frame outs)
                   (fq468-g50-final-rms-vector-frame (+ 1 row) (+ 4 k) frame outs))))
   :hints (("Goal"
            :use (fq468-g50-final-rms-input-pair-captures-the-owned-layer-five-row
                  (:instance fq468-final-rms-pair-retains-earlier-vector-words (n row))
                  (:instance fq468-final-rms-input-live-qualifies-the-vector-clock
                             (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                  (:instance fq468-final-rms-input-live-qualifies-the-vector-clock
                             (k (+ 2 k)) (outs (fsm-eval envs initst (g50-candidate-board-fsm)))))
            :expand ((fq468-g50-final-rms-vector-frame (+ 1 row) (+ 4 k) frame
                      (fsm-eval envs initst (g50-candidate-board-fsm))))
            :in-theory (e/d (fq468-g50-final-rms-input-pair-clocks)
                            (fsm-eval g50-candidate-board-fsm fq468-g50-final-rms-vector-frame
                             fq468-g50-final-rms-vector-cell fq468-g50-final-rms-input-position
                             fq468-g50-layer-five-resident-frame fq468-g50-final-rms-input-live
                             fq468-g50-final-rms-relay-clock fq468-g50-final-rms-vector-clock
                             fq468-projection-tile-pin nth loghead
                             (:e fq468-final-rms-vector-ram-fsm-output-map)))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defun fq468-final-rms-input-induct (n row k)
   (if (zp n)
       (list row k)
     (fq468-final-rms-input-induct (1- n) (+ 1 row) (+ 4 k)))))

(defthm fq468-g50-final-rms-input-window-loads-the-layer-five-frame-in-order
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (next (+ row n))
         (end (+ k (* 4 n))))
    (implies (and (natp n) (natp row) (natp k) (<= next 256)
                  (fq468-g50-final-rms-input-position row nil k outs)
                  (fq468-g50-final-rms-input-window n k envs outs)
                  (fq468-g50-layer-five-resident-frame 256 k frame outs)
                  (fq468-g50-final-rms-vector-frame row k frame outs))
             (and (fq468-g50-final-rms-input-position next nil end outs)
                  (fq468-g50-layer-five-resident-frame 256 end frame outs)
                  (fq468-g50-final-rms-vector-frame next end frame outs))))
  :hints (("Goal"
           :induct (fq468-final-rms-input-induct n row k)
           :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-g50-final-rms-input-pair-clocks
                               fq468-g50-final-rms-input-position fq468-g50-layer-five-resident-frame
                               fq468-g50-final-rms-vector-frame)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq468-final-rms-input-pair-extends-the-resident-vector
           :in-theory (enable unsigned-byte-p integer-range-p)
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq468-final-rms-input-window-splits-at-the-next-row
   (implies (and (natp prefix) (natp suffix) (natp k))
            (equal (fq468-g50-final-rms-input-window (+ prefix suffix) k envs outs)
                   (and (fq468-g50-final-rms-input-window prefix k envs outs)
                        (fq468-g50-final-rms-input-window suffix (+ k (* 4 prefix)) envs outs))))
   :hints (("Goal"
            :induct (fq468-g50-final-rms-input-window prefix k envs outs)
            :in-theory (disable fq468-g50-final-rms-input-pair-clocks)
            :do-not '(generalize eliminate-destructors)))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-last-send-initializes-the-physical-square-scan
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (edge (fq468-final-rms-input-edge-fsm-output-map))
          (word (fq468-projection-tile-pin 'word-seen edge k outs)))
     (implies (and (fq468-g50-final-rms-input-position 255 t k outs)
                   (fq468-g50-final-rms-input-live k envs outs)
                   (unsigned-byte-p 16 word) (not (equal word 32768)))
              (and (equal (fq468-projection-tile-pin 'next-lane edge (+ 2 k) outs) 0)
                   (equal (fq468-projection-tile-pin 'next-square-sum edge (+ 2 k) outs) 0)
                   (equal (fq468-projection-tile-pin 'next-output-row edge (+ 2 k) outs) 0))))
   :hints (("Goal"
            :use ((:instance fq468-g50-final-rms-last-write-opens-the-square-scan-at-zero
                             (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
            :in-theory (e/d (fq468-g50-final-rms-input-position fq468-g50-final-rms-input-live
                             fq468-projection-tile-pin)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take fix
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-owned-last-pair-opens-the-zeroed-square-scan
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (edge (fq468-final-rms-input-edge-fsm-output-map)))
     (implies (and (fq468-g50-final-rms-input-position 255 nil k outs)
                   (fq468-g50-final-rms-input-pair-clocks k envs outs)
                   (fq468-g50-layer-five-resident-frame 256 k frame outs))
              (and (equal (fq468-projection-tile-pin 'next-lane edge (+ 4 k) outs) 0)
                   (equal (fq468-projection-tile-pin 'next-square-sum edge (+ 4 k) outs) 0)
                   (equal (fq468-projection-tile-pin 'next-output-row edge (+ 4 k) outs) 0))))
   :hints (("Goal"
            :use ((:instance fq468-layer-five-frame-selects-a-known-legal-word
                             (row 255) (n 256) (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                  (:instance fq468-final-rms-input-read-controls-the-next-send (row 255))
                  (:instance fq468-final-rms-input-read-registers-its-layer-five-word (row 255))
                  (:instance fq468-final-rms-last-send-initializes-the-physical-square-scan (k (+ 2 k))))
            :in-theory (e/d (fq468-g50-final-rms-input-pair-clocks)
                            (fsm-eval g50-candidate-board-fsm fq468-g50-final-rms-input-position
                             fq468-g50-final-rms-input-live fq468-g50-final-rms-relay-clock
                             fq468-g50-layer-five-resident-frame fq468-g50-layer-five-cell
                             fq468-projection-tile-pin loghead nth
                             (:e fq468-final-rms-input-edge-fsm-output-map)))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-final-rms-all-256-inputs-open-the-zeroed-square-scan
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (edge (fq468-final-rms-input-edge-fsm-output-map))
         (end (+ 1024 k)))
    (implies (and (natp k)
                  (fq468-g50-final-rms-input-position 0 nil k outs)
                  (fq468-g50-final-rms-input-window 256 k envs outs)
                  (fq468-g50-layer-five-resident-frame 256 k frame outs))
             (and (fq468-g50-final-rms-input-position 256 nil end outs)
                  (fq468-g50-final-rms-vector-frame 256 end frame outs)
                  (equal (fq468-projection-tile-pin 'next-lane edge end outs) 0)
                  (equal (fq468-projection-tile-pin 'next-square-sum edge end outs) 0)
                  (equal (fq468-projection-tile-pin 'next-output-row edge end outs) 0))))
  :hints (("Goal"
           :use ((:instance fq468-g50-final-rms-input-window-loads-the-layer-five-frame-in-order (n 255) (row 0))
                 (:instance fq468-g50-final-rms-input-window-loads-the-layer-five-frame-in-order (n 256) (row 0))
                 (:instance fq468-final-rms-input-window-splits-at-the-next-row
                            (prefix 255) (suffix 1) (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-final-rms-owned-last-pair-opens-the-zeroed-square-scan (k (+ 1020 k))))
           :expand ((fq468-g50-final-rms-input-window 1 (+ 1020 k) envs
                     (fsm-eval envs initst (g50-candidate-board-fsm)))
                    (fq468-g50-final-rms-vector-frame 0 k frame
                     (fsm-eval envs initst (g50-candidate-board-fsm))))
           :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-g50-final-rms-input-position
                               fq468-g50-final-rms-input-window fq468-g50-final-rms-input-pair-clocks
                               fq468-g50-layer-five-resident-frame fq468-g50-final-rms-vector-frame
                               fq468-projection-tile-pin (:e fq468-final-rms-input-edge-fsm-output-map))
           :do-not-induct t))
  :rule-classes nil)
