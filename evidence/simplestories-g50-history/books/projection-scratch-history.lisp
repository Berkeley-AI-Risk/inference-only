(in-package "SV")

(include-book "projection-tile-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-projection-scratch-rows (stage)
  (cond ((or (equal stage 1) (equal stage 4)) 256)
        ((member-equal stage '(2 3 5)) 128)
        (t 0)))

(defund fq468-projection-scratch-cell (rows row ram k outs)
  (4vec-part-select (* 16 (- (1- rows) row)) 16
                    (fq468-projection-tile-pin 'memory ram k outs)))

(defund fq468-projection-scratch-takes-result (normalizer k outs)
  (and (equal (fq468-projection-tile-pin 'result-valid normalizer k outs) 1)
       (equal (fq468-projection-tile-pin 'result-ready normalizer k outs) 1)))

(defund fq468-projection-scratch-cell-clock (rows row ram k outs)
  (equal (fq468-projection-scratch-cell rows row ram (+ 2 k) outs)
         (if (and (equal (fq468-projection-tile-pin 'write ram k outs) 1)
                  (equal (fq468-projection-tile-pin 'write-row ram k outs) row))
             (fq468-projection-tile-pin 'write-word ram k outs)
           (fq468-projection-scratch-cell rows row ram k outs))))

; The ordinary Q/K/V and rotary Q/K jobs share the physical result stores.
; The controller output cursor is sampled separately from the offered rank.
(defund fq468-projection-scratch-store-clock (stage rank row normalizer datapath ram k outs)
  (let* ((rows (fq468-projection-scratch-rows stage))
         (cursor (fq468-projection-tile-pin 'output-index datapath k outs))
         (take (fq468-projection-scratch-takes-result normalizer k outs))
         (ordered (and (equal (fq468-projection-tile-pin 'result-row normalizer k outs) cursor)
                       (equal (fq468-projection-tile-pin 'result-last normalizer k outs)
                              (if (equal cursor (1- rows)) 1 0)))))
    (and (equal (fq468-projection-tile-pin 'phase datapath k outs)
                (if (or (equal stage 4) (equal stage 5)) 3 2))
         (equal (fq468-projection-tile-pin 'stage datapath k outs) stage)
         (equal (fq468-projection-tile-pin 'locked datapath k outs) 1)
         (equal (fq468-projection-tile-pin 'clear datapath k outs) 0)
         (equal (fq468-projection-tile-pin 'fault datapath k outs) 0)
         (equal (fq468-projection-tile-pin 'child-fault datapath k outs) 0)
         (equal (fq468-projection-tile-pin 'upstream-fault datapath k outs) 0)
         (implies take (and (< rank rows) (equal cursor rank) ordered))
         (equal (fq468-projection-tile-pin 'write ram k outs) (if (and take ordered) 1 0))
         (equal (fq468-projection-tile-pin 'write-row ram k outs)
                (loghead (if (equal rows 256) 8 7) cursor))
         (equal (fq468-projection-tile-pin 'write-word ram k outs)
                (fq468-projection-tile-pin 'result-word normalizer k outs))
         (equal (fq468-projection-tile-pin 'stored-exponent ram (+ 2 k) outs)
                (if take (fq468-projection-tile-pin 'result-exponent normalizer k outs)
                  (fq468-projection-tile-pin 'stored-exponent ram k outs)))
         (fq468-projection-scratch-cell-clock rows row ram k outs))))

(defun fq468-projection-scratch-accepted-count (n k normalizer outs)
  (if (zp n)
      0
    (+ (if (fq468-projection-scratch-takes-result normalizer k outs) 1 0)
       (fq468-projection-scratch-accepted-count (1- n) (+ 2 k) normalizer outs))))

(defun fq468-projection-scratch-capture-window (n k stage rank row values exponent normalizer datapath ram outs)
  (if (zp n)
      t
    (let ((take (fq468-projection-scratch-takes-result normalizer k outs)))
      (and (fq468-projection-scratch-store-clock stage rank row normalizer datapath ram k outs)
           (implies take
                    (and (equal (fq468-projection-tile-pin 'result-word normalizer k outs)
                                (loghead 16 (nth rank values)))
                         (equal (fq468-projection-tile-pin 'result-exponent normalizer k outs)
                                (loghead 8 exponent))))
           (fq468-projection-scratch-capture-window
            (1- n) (+ 2 k) stage (if take (+ 1 rank) rank) row values exponent normalizer datapath ram outs)))))

(local (defthm fq468-projection-scratch-store-to-the-indexed-cell
  (let* ((rows (fq468-projection-scratch-rows stage))
         (take (fq468-projection-scratch-takes-result normalizer k outs)))
    (implies (and (natp rank) (fq468-projection-scratch-store-clock stage rank row normalizer datapath ram k outs))
             (equal (fq468-projection-scratch-cell rows row ram (+ 2 k) outs)
                    (if (and take (equal rank row))
                        (fq468-projection-tile-pin 'result-word normalizer k outs)
                      (fq468-projection-scratch-cell rows row ram k outs)))))
  :hints (("Goal" :in-theory (e/d (fq468-projection-scratch-rows fq468-projection-scratch-store-clock
                                  fq468-projection-scratch-cell-clock acl2::loghead-identity
                                  unsigned-byte-p integer-range-p)
                                 (loghead))))
  :rule-classes nil))

(defthm fq468-projection-scratch-retains-the-indexed-results-and-exponent
  (let* ((end (+ k (* 2 n)))
         (written (fq468-projection-scratch-accepted-count n k normalizer outs))
         (rows (fq468-projection-scratch-rows stage)))
    (implies (and (natp n) (natp k) (natp rank) (natp row) (< row rows)
                  (fq468-projection-scratch-capture-window n k stage rank row values exponent normalizer datapath ram outs))
             (and (equal (fq468-projection-scratch-cell rows row ram end outs)
                         (if (and (<= rank row) (< row (+ rank written)))
                             (loghead 16 (nth row values))
                           (fq468-projection-scratch-cell rows row ram k outs)))
                  (equal (fq468-projection-tile-pin 'stored-exponent ram end outs)
                         (if (< 0 written) (loghead 8 exponent)
                           (fq468-projection-tile-pin 'stored-exponent ram k outs))))))
  :hints (("Goal"
           :induct (fq468-projection-scratch-capture-window n k stage rank row values exponent normalizer datapath ram outs)
           :in-theory (disable fq468-projection-scratch-rows loghead nth))
          ("Subgoal *1/2"
           :use (fq468-projection-scratch-store-to-the-indexed-cell)
           :in-theory (enable fq468-projection-scratch-store-clock)))
  :rule-classes nil)

(defun fq468-projection-scratch-hold-window (n k rows row ram outs)
  (if (zp n)
      t
    (and (fq468-projection-scratch-cell-clock rows row ram k outs)
         (or (not (equal (fq468-projection-tile-pin 'write ram k outs) 1))
             (not (equal (fq468-projection-tile-pin 'write-row ram k outs) row)))
         (equal (fq468-projection-tile-pin 'stored-exponent ram (+ 2 k) outs)
                (fq468-projection-tile-pin 'stored-exponent ram k outs))
         (fq468-projection-scratch-hold-window (1- n) (+ 2 k) rows row ram outs))))

(local (defthm fq468-projection-scratch-holds-the-watched-cell
  (implies (and (natp n) (natp k) (fq468-projection-scratch-hold-window n k rows row ram outs))
           (and (equal (fq468-projection-scratch-cell rows row ram (+ k (* 2 n)) outs)
                       (fq468-projection-scratch-cell rows row ram k outs))
                (equal (fq468-projection-tile-pin 'stored-exponent ram (+ k (* 2 n)) outs)
                       (fq468-projection-tile-pin 'stored-exponent ram k outs))))
  :hints (("Goal" :induct (fq468-projection-scratch-hold-window n k rows row ram outs)
           :in-theory (enable fq468-projection-scratch-cell-clock)))
  :rule-classes nil))

(defthm fq468-projection-scratch-read-delivers-the-completed-frame-word
  (let* ((rows (fq468-projection-scratch-rows stage))
         (end (+ k (* 2 n)))
         (read (+ end (* 2 gap))))
    (implies (and (natp n) (natp k) (natp gap) (natp row) (< row rows)
                  (equal (fq468-projection-scratch-accepted-count n k normalizer outs) rows)
                  (fq468-projection-scratch-capture-window n k stage 0 row values exponent normalizer datapath ram outs)
                  (fq468-projection-scratch-hold-window gap end rows row ram outs)
                  (equal (fq468-projection-tile-pin 'read ram read outs) 1)
                  (equal (fq468-projection-tile-pin 'read-row ram read outs) row)
                  (equal (fq468-projection-tile-pin 'read-word ram (+ 2 read) outs)
                         (fq468-projection-scratch-cell rows row ram read outs)))
             (and (equal (fq468-projection-tile-pin 'read-word ram (+ 2 read) outs)
                         (loghead 16 (nth row values)))
                  (equal (fq468-projection-tile-pin 'stored-exponent ram read outs) (loghead 8 exponent)))))
  :hints (("Goal"
           :use ((:instance fq468-projection-scratch-retains-the-indexed-results-and-exponent (rank 0))
                 (:instance fq468-projection-scratch-holds-the-watched-cell
                            (k (+ k (* 2 n))) (n gap) (rows (fq468-projection-scratch-rows stage))))
           :in-theory (disable fq468-projection-scratch-hold-window fq468-projection-scratch-capture-window
                               fq468-projection-scratch-accepted-count fq468-projection-scratch-rows loghead nth)
           :do-not-induct t))
  :rule-classes nil)
