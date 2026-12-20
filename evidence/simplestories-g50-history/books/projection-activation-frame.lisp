(in-package "SV")

(include-book "projection-activation-schedule" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; The guarded shared RAM also serves the 682-column down projection. Q, K
; and V use the first 256 rows, starting at the high end of this array.
(defund fq468-projection-activation-cell (column map k outs)
  (4vec-part-select (* 16 (- 681 column)) 16 (fq468-frame-buffer-pin map 'memory-seen k outs)))

(defund fq468-projection-activation-load-clock (map k row frame outs)
  (let ((write (fq468-frame-buffer-pin map 'write-seen k outs)))
    (and (unsigned-byte-p 1 write)
         (implies (equal write 1)
                  (and (unsigned-byte-p 8 row)
                       (equal (fq468-frame-buffer-pin map 'write-row-seen k outs) row)
                       (equal (fq468-frame-buffer-pin map 'write-word-seen k outs)
                              (loghead 16 (nth row frame))))))))

(defund fq468-projection-activation-load-next (map k row outs)
  (if (equal (fq468-frame-buffer-pin map 'write-seen k outs) 1) (+ 1 row) row))

(defun fq468-projection-activation-load-window (n map k row frame outs)
  (if (zp n)
      t
    (and (fq468-projection-activation-load-clock map k row frame outs)
         (fq468-projection-activation-load-window
          (1- n) map (+ 2 k) (fq468-projection-activation-load-next map k row outs) frame outs))))

(defun fq468-projection-activation-load-count (n map k outs)
  (if (zp n)
      0
    (+ (if (equal (fq468-frame-buffer-pin map 'write-seen k outs) 1) 1 0)
       (fq468-projection-activation-load-count (1- n) map (+ 2 k) outs))))

(defthm fq468-projection-activation-load-identifies-each-original-write
  (let ((store (fq468-frame-buffer-latest-clock :write nil column n k map outs))
        (end-row (+ row (fq468-projection-activation-load-count n map k outs))))
    (implies (and (natp n) (natp k) (natp row) (natp column)
                  (fq468-projection-activation-load-window n map k row frame outs))
             (and (iff store (and (<= row column) (< column end-row)))
                  (implies store
                           (equal (fq468-frame-buffer-pin map 'write-word-seen store outs)
                                  (loghead 16 (nth column frame)))))))
  :hints (("Goal"
           :induct (fq468-projection-activation-load-window n map k row frame outs)
           :in-theory (e/d (fq468-projection-activation-load-window fq468-projection-activation-load-count
                            fq468-projection-activation-load-clock fq468-projection-activation-load-next
                            fq468-frame-buffer-latest-clock fq468-frame-buffer-transfers)
                           (fq468-frame-buffer-pin loghead nth unsigned-byte-p))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

(defund fq468-projection-activation-cell-step (column map k outs)
  (equal (fq468-projection-activation-cell column map (+ 2 k) outs)
         (if (fq468-frame-buffer-transfers :write nil column map k outs)
             (fq468-frame-buffer-pin map 'write-word-seen k outs)
           (fq468-projection-activation-cell column map k outs))))

(defun fq468-projection-activation-cell-window (n column map k outs)
  (if (zp n)
      t
    (and (fq468-projection-activation-cell-step column map k outs)
         (fq468-projection-activation-cell-window (1- n) column map (+ 2 k) outs))))

(defthm fq468-projection-activation-cell-is-its-latest-physical-write
  (let ((store (fq468-frame-buffer-latest-clock :write nil column n k map outs)))
    (implies (and (natp n) (natp k) (fq468-projection-activation-cell-window n column map k outs))
             (equal (fq468-projection-activation-cell column map (fq468-after-clocks n k) outs)
                    (if store (fq468-frame-buffer-pin map 'write-word-seen store outs)
                      (fq468-projection-activation-cell column map k outs)))))
  :hints (("Goal" :induct (fq468-projection-activation-cell-window n column map k outs)
           :in-theory (e/d (fq468-projection-activation-cell-window fq468-projection-activation-cell-step
                            fq468-frame-buffer-latest-clock fq468-after-clocks)
                           (fq468-projection-activation-cell fq468-frame-buffer-transfers fq468-frame-buffer-pin))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

(defthm fq468-projection-load-prefix-initializes-an-accepted-column
  (implies (and (natp n) (natp epoch) (unsigned-byte-p 8 column)
                (< column (fq468-projection-activation-load-count n map epoch outs))
                (fq468-projection-activation-load-window n map epoch 0 frame outs)
                (fq468-projection-activation-cell-window n column map epoch outs))
           (equal (fq468-projection-activation-cell column map (fq468-after-clocks n epoch) outs)
                  (loghead 16 (nth column frame))))
  :hints (("Goal" :use ((:instance fq468-projection-activation-load-identifies-each-original-write (row 0) (k epoch))
                        (:instance fq468-projection-activation-cell-is-its-latest-physical-write (k epoch)))
           :in-theory (e/d (unsigned-byte-p integer-range-p)
                           (fq468-projection-activation-load-window fq468-projection-activation-load-count
                            fq468-projection-activation-cell-window fq468-projection-activation-cell
                            fq468-after-clocks fq468-frame-buffer-latest-clock fq468-frame-buffer-pin loghead nth))
           :do-not-induct t))
  :rule-classes nil)
