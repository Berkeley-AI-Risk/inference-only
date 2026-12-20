(in-package "SV")

(include-book "q-operand-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-frame-buffer-pin (map key k outs)
  (lhs-eval-zx (cadr (hons-get key map)) (nth k outs)))

(defund fq468-frame-buffer-cell (map row k outs)
  (4vec-part-select (* 16 (- 255 row)) 16 (fq468-frame-buffer-pin map 'memory-seen k outs)))

(defund fq468-frame-buffer-transfers (kind read-tag row map k outs)
  (if (eq kind :read)
      (equal (fq468-frame-buffer-pin map 'read-seen k outs) read-tag)
    (and (equal (fq468-frame-buffer-pin map 'write-seen k outs) 1)
         (equal (fq468-frame-buffer-pin map 'write-row-seen k outs) row))))

; Return nil for an untouched row. A write at sample zero is a distinct witness.
(defun fq468-frame-buffer-latest-clock (kind read-tag row n k map outs)
  (if (zp n)
      nil
    (or (fq468-frame-buffer-latest-clock kind read-tag row (1- n) (+ 2 k) map outs)
        (and (fq468-frame-buffer-transfers kind read-tag row map k outs) k))))

(defund fq468-frame-buffer-cell-step (map row k outs)
  (equal (fq468-frame-buffer-cell map row (+ 2 k) outs)
         (if (fq468-frame-buffer-transfers :write nil row map k outs)
             (fq468-frame-buffer-pin map 'write-word-seen k outs)
           (fq468-frame-buffer-cell map row k outs))))

(defund fq468-frame-buffer-reader-step (map read-tag k outs)
  (equal (fq468-frame-buffer-pin map 'saved-word-seen (+ 2 k) outs)
         (if (fq468-frame-buffer-transfers :read read-tag nil map k outs)
             (fq468-frame-buffer-cell map (fq468-frame-buffer-pin map 'read-row-seen k outs) k outs)
           (fq468-frame-buffer-pin map 'saved-word-seen k outs))))

(defun fq468-frame-buffer-cell-window (n k map row outs)
  (if (zp n)
      t
    (and (fq468-frame-buffer-cell-step map row k outs)
         (fq468-frame-buffer-cell-window (1- n) (+ 2 k) map row outs))))

(defun fq468-frame-buffer-reader-window (n k map read-tag outs)
  (if (zp n)
      t
    (and (fq468-frame-buffer-reader-step map read-tag k outs)
         (fq468-frame-buffer-reader-window (1- n) (+ 2 k) map read-tag outs))))

(defthm fq468-frame-buffer-sample-offset-is-linear
  (implies (and (natp n) (natp k))
           (equal (fq468-after-clocks n k) (+ k (* 2 n))))
  :hints (("Goal" :induct (fq468-after-clocks n k) :in-theory (enable fq468-after-clocks))))

(defthm fq468-frame-buffer-latest-clock-extends-by-one-sample
  (let ((end (fq468-after-clocks n k)))
    (implies (and (natp n) (natp k))
             (equal (fq468-frame-buffer-latest-clock kind read-tag row (+ 1 n) k map outs)
                    (if (fq468-frame-buffer-transfers kind read-tag row map end outs)
                        end
                      (fq468-frame-buffer-latest-clock kind read-tag row n k map outs)))))
  :hints (("Goal" :induct (fq468-frame-buffer-latest-clock kind read-tag row n k map outs)
           :in-theory (e/d (fq468-frame-buffer-latest-clock)
                           (fq468-after-clocks fq468-frame-buffer-transfers))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :expand ((fq468-frame-buffer-latest-clock kind read-tag row (+ 1 n) k map outs)))
          ("Subgoal *1/1"
           :expand ((fq468-frame-buffer-latest-clock kind read-tag row 1 k map outs))))
  :rule-classes nil)

(defthm fq468-frame-buffer-latest-clock-selects-an-observed-transfer
  (let ((clock (fq468-frame-buffer-latest-clock kind read-tag row n k map outs)))
    (implies (and (natp n) (natp k) clock)
             (and (natp clock) (<= k clock) (< clock (fq468-after-clocks n k))
                  (evenp (- clock k))
                  (fq468-frame-buffer-transfers kind read-tag row map clock outs))))
  :hints (("Goal" :induct (fq468-frame-buffer-latest-clock kind read-tag row n k map outs)
           :in-theory (e/d (fq468-frame-buffer-latest-clock evenp)
                           (fq468-after-clocks fq468-frame-buffer-transfers))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

(defthm fq468-frame-buffer-cell-follows-its-latest-write
  (let ((write (fq468-frame-buffer-latest-clock :write nil row n k map outs)))
    (implies (and (natp k) (fq468-frame-buffer-cell-window n k map row outs))
             (equal (fq468-frame-buffer-cell map row (fq468-after-clocks n k) outs)
                    (if write (fq468-frame-buffer-pin map 'write-word-seen write outs)
                      (fq468-frame-buffer-cell map row k outs)))))
  :hints (("Goal" :induct (fq468-frame-buffer-cell-window n k map row outs)
           :in-theory (e/d (fq468-frame-buffer-cell-window fq468-frame-buffer-cell-step
                            fq468-frame-buffer-latest-clock fq468-after-clocks)
                           (fq468-frame-buffer-cell fq468-frame-buffer-pin fq468-frame-buffer-transfers))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

(defthm fq468-frame-buffer-latch-follows-its-latest-read
  (let ((read-clock (fq468-frame-buffer-latest-clock :read read-tag nil n k map outs)))
    (implies (and (natp k) (fq468-frame-buffer-reader-window n k map read-tag outs))
             (equal (fq468-frame-buffer-pin map 'saved-word-seen (fq468-after-clocks n k) outs)
                    (if read-clock
                        (fq468-frame-buffer-cell map (fq468-frame-buffer-pin map 'read-row-seen read-clock outs) read-clock outs)
                      (fq468-frame-buffer-pin map 'saved-word-seen k outs)))))
  :hints (("Goal" :induct (fq468-frame-buffer-reader-window n k map read-tag outs)
           :in-theory (e/d (fq468-frame-buffer-reader-window fq468-frame-buffer-reader-step
                            fq468-frame-buffer-latest-clock fq468-after-clocks)
                           (fq468-frame-buffer-cell fq468-frame-buffer-pin fq468-frame-buffer-transfers))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

(defthm fq468-frame-buffer-latch-supplies-the-write-selected-by-its-read
  (let* ((read-clock (fq468-frame-buffer-latest-clock :read read-tag nil n k map outs))
         (row (fq468-frame-buffer-pin map 'read-row-seen read-clock outs))
         (prefix (/ (- read-clock k) 2))
         (write (fq468-frame-buffer-latest-clock :write nil row prefix k map outs)))
    (implies (and (natp k) (natp n) read-clock
                  (fq468-frame-buffer-reader-window n k map read-tag outs)
                  (fq468-frame-buffer-cell-window prefix k map row outs))
             (and (natp prefix) (< prefix n)
                  (equal (fq468-frame-buffer-pin map 'saved-word-seen (fq468-after-clocks n k) outs)
                         (if write (fq468-frame-buffer-pin map 'write-word-seen write outs)
                           (fq468-frame-buffer-cell map row k outs))))))
  :hints (("Goal"
           :use ((:instance fq468-frame-buffer-latest-clock-selects-an-observed-transfer
                   (kind :read) (row nil))
                 fq468-frame-buffer-latch-follows-its-latest-read
                 (:instance fq468-frame-buffer-cell-follows-its-latest-write
                   (row (fq468-frame-buffer-pin map 'read-row-seen
                           (fq468-frame-buffer-latest-clock :read read-tag nil n k map outs) outs))
                   (n (/ (- (fq468-frame-buffer-latest-clock :read read-tag nil n k map outs) k) 2))))
           :in-theory (e/d (evenp)
                           (fq468-after-clocks fq468-frame-buffer-latest-clock fq468-frame-buffer-transfers
                            fq468-frame-buffer-pin fq468-frame-buffer-cell
                            fq468-frame-buffer-cell-window fq468-frame-buffer-reader-window))
           :do-not-induct t))
  :rule-classes nil)
