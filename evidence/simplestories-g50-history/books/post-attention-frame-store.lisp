(in-package "SV")

(include-book "projection-scratch-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-post-frame-store-phase (stage)
  (case stage
    ((8 14) 2)
    ((9 15) 6)
    (10 1)
    (otherwise nil)))

(defund fq468-post-frame-store-index (datapath k outs)
  (if (equal (fq468-projection-tile-pin 'output-done datapath k outs) 1)
      256
    (nfix (fq468-projection-tile-pin 'output-index datapath k outs))))

; O and DOWN store the normalizer into output scratch, both residual
; stages store it into hidden state, and post-RMS stores its service
; results into RMS scratch. Each case has 256 rows and a common exponent.
(defund fq468-post-frame-store-clock (stage row values exponent source datapath ram k outs)
  (let* ((next (+ 2 k))
         (phase (fq468-post-frame-store-phase stage))
         (index (fq468-projection-tile-pin 'output-index datapath k outs))
         (done (equal (fq468-projection-tile-pin 'output-done datapath k outs) 1))
         (take (fq468-projection-scratch-takes-result source k outs)))
    (and phase
         (equal (fq468-projection-tile-pin 'phase datapath k outs) phase)
         (equal (fq468-projection-tile-pin 'stage datapath k outs) stage)
         (equal (fq468-projection-tile-pin 'locked datapath k outs) 1)
         (equal (fq468-projection-tile-pin 'clear datapath k outs) 0)
         (equal (fq468-projection-tile-pin 'fault datapath k outs) 0)
         (equal (fq468-projection-tile-pin 'upstream-fault datapath k outs) 0)
         (equal (fq468-projection-tile-pin 'child-fault datapath k outs) 0)
         (implies (member-equal stage '(9 15))
                  (equal (fq468-projection-tile-pin 'ingress-write datapath k outs) 0))
         (unsigned-byte-p 8 index)
         (implies take
                  (and (not done)
                       (equal (fq468-projection-tile-pin 'result-row source k outs) index)
                       (equal (fq468-projection-tile-pin 'result-last source k outs)
                              (if (equal index 255) 1 0))
                       (equal (fq468-projection-tile-pin 'result-word source k outs)
                              (loghead 16 (nth index values)))
                       (equal (fq468-projection-tile-pin 'result-exponent source k outs)
                              (loghead 8 exponent))
                       (equal (fq468-projection-tile-pin 'write-row ram k outs) index)
                       (equal (fq468-projection-tile-pin 'write-word ram k outs)
                              (fq468-projection-tile-pin 'result-word source k outs))))
         (equal (fq468-projection-tile-pin 'write ram k outs) (if take 1 0))
         (equal (fq468-projection-tile-pin 'output-index datapath next outs)
                (if (and take (< index 255)) (+ 1 index) index))
         (equal (fq468-projection-tile-pin 'output-done datapath next outs)
                (if (or done (and take (equal index 255))) 1 0))
         (equal (fq468-projection-tile-pin 'stored-exponent ram next outs)
                (if take (loghead 8 exponent)
                  (fq468-projection-tile-pin 'stored-exponent ram k outs)))
         (fq468-projection-scratch-cell-clock 256 row ram k outs))))

(defun fq468-post-frame-store-window
    (n k stage row values exponent source datapath ram outs)
  (if (zp n)
      t
    (and (fq468-post-frame-store-clock stage row values exponent source datapath ram k outs)
         (fq468-post-frame-store-window (1- n) (+ 2 k) stage row values exponent
                                        source datapath ram outs))))

(local
 (defthm fq468-post-frame-store-clock-advances-only-the-qualified-row
   (let ((index (fq468-post-frame-store-index datapath k outs))
         (next (+ 2 k))
         (take (fq468-projection-scratch-takes-result source k outs)))
     (implies (fq468-post-frame-store-clock stage row values exponent source datapath ram k outs)
              (and (equal (fq468-post-frame-store-index datapath next outs) (+ index (if take 1 0)))
                   (equal (fq468-projection-scratch-cell 256 row ram next outs)
                          (if (and take (equal index row)) (loghead 16 (nth row values))
                            (fq468-projection-scratch-cell 256 row ram k outs)))
                   (equal (fq468-projection-tile-pin 'stored-exponent ram next outs)
                          (if take (loghead 8 exponent)
                            (fq468-projection-tile-pin 'stored-exponent ram k outs))))))
   :hints (("Goal"
            :in-theory (e/d (fq468-post-frame-store-clock fq468-post-frame-store-index
                             fq468-projection-scratch-cell-clock
                             unsigned-byte-p integer-range-p)
                            (fq468-projection-scratch-takes-result loghead nth))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-post-frame-store-retains-the-qualified-results
  (let* ((index (fq468-post-frame-store-index datapath k outs))
         (count (fq468-projection-scratch-accepted-count n k source outs))
         (end (+ k (* 2 n))))
    (implies (and (natp n) (natp k) (natp row) (< row 256)
                  (fq468-post-frame-store-window n k stage row values exponent source datapath ram outs))
             (and (equal (fq468-post-frame-store-index datapath end outs) (+ index count))
                  (equal (fq468-projection-scratch-cell 256 row ram end outs)
                         (if (and (<= index row) (< row (+ index count)))
                             (loghead 16 (nth row values))
                           (fq468-projection-scratch-cell 256 row ram k outs)))
                  (equal (fq468-projection-tile-pin 'stored-exponent ram end outs)
                         (if (< 0 count) (loghead 8 exponent)
                           (fq468-projection-tile-pin 'stored-exponent ram k outs))))))
  :hints (("Goal"
           :induct (fq468-post-frame-store-window n k stage row values exponent source datapath ram outs)
           :in-theory (disable fq468-post-frame-store-index fq468-post-frame-store-clock
                               fq468-projection-scratch-takes-result loghead nth))
          ("Subgoal *1/2" :use (fq468-post-frame-store-clock-advances-only-the-qualified-row)))
  :rule-classes nil)

(local
 (defthm fq468-post-frame-hold-retains-row-and-exponent
   (implies (and (natp n) (natp k) (fq468-projection-scratch-hold-window n k 256 row ram outs))
            (and (equal (fq468-projection-scratch-cell 256 row ram (+ k (* 2 n)) outs)
                        (fq468-projection-scratch-cell 256 row ram k outs))
                 (equal (fq468-projection-tile-pin 'stored-exponent ram (+ k (* 2 n)) outs)
                        (fq468-projection-tile-pin 'stored-exponent ram k outs))))
   :hints (("Goal" :induct (fq468-projection-scratch-hold-window n k 256 row ram outs)
            :in-theory (enable fq468-projection-scratch-cell-clock)))
   :rule-classes nil))

(defthm fq468-post-frame-read-uses-the-completed-stored-result
  (let* ((end (+ k (* 2 n)))
         (read (+ end (* 2 gap))))
    (implies (and (natp n) (natp k) (natp gap) (natp row) (< row 256)
                  (equal (fq468-projection-tile-pin 'output-index datapath k outs) 0)
                  (equal (fq468-projection-tile-pin 'output-done datapath k outs) 0)
                  (equal (fq468-projection-tile-pin 'output-done datapath end outs) 1)
                  (fq468-post-frame-store-window n k stage row values exponent source datapath ram outs)
                  (fq468-projection-scratch-hold-window gap end 256 row ram outs)
                  (equal (fq468-projection-tile-pin 'read ram read outs) 1)
                  (equal (fq468-projection-tile-pin 'read-row ram read outs) row)
                  (equal (fq468-projection-tile-pin 'read-word ram (+ 2 read) outs)
                         (fq468-projection-scratch-cell 256 row ram read outs)))
             (and (equal (fq468-projection-scratch-accepted-count n k source outs) 256)
                  (equal (fq468-projection-scratch-cell 256 row ram read outs) (loghead 16 (nth row values)))
                  (equal (fq468-projection-tile-pin 'read-word ram (+ 2 read) outs) (loghead 16 (nth row values)))
                  (equal (fq468-projection-tile-pin 'stored-exponent ram read outs) (loghead 8 exponent)))))
  :hints (("Goal" :use (fq468-post-frame-store-retains-the-qualified-results
                       (:instance fq468-post-frame-hold-retains-row-and-exponent (k (+ k (* 2 n))) (n gap)))
           :in-theory (e/d (fq468-post-frame-store-index)
                           (fq468-post-frame-store-window fq468-projection-scratch-accepted-count
                            fq468-projection-scratch-hold-window loghead nth))
           :do-not-induct t))
  :rule-classes nil)
