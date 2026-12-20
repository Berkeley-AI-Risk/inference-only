(in-package "SV")

(include-book "embedding-auth-ddr-receive-index" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun fq468-ddr-fill-return-count (n k outs)
  (if (zp n)
      0
    (+ (if (equal (fq468-ddr-fill-pin 'receive-seen k outs) 1) 1 0)
       (fq468-ddr-fill-return-count (1- n) (+ 2 k) outs))))

(defun fq468-ddr-fill-return-offset (row n k outs)
  (if (zp n)
      0
    (if (equal (fq468-ddr-fill-pin 'receive-seen k outs) 1)
        (if (zp row)
            0
          (+ 1 (fq468-ddr-fill-return-offset (1- row) (1- n) (+ 2 k) outs)))
      (+ 1 (fq468-ddr-fill-return-offset row (1- n) (+ 2 k) outs)))))

(defthm fq468-g50-ddr-fill-count-is-the-number-of-accepted-returns
  (let* ((outs (fq468-outputs envs initst))
         (received (fq468-ddr-fill-pin 'received-seen k outs)))
    (implies (and (natp received) (fq468-ddr-fill-window n k envs outs))
             (equal (fq468-ddr-fill-pin 'received-seen (fq468-after-clocks n k) outs)
                    (+ received (fq468-ddr-fill-return-count n k outs)))))
  :hints (("Goal"
           :induct (fq468-ddr-fill-return-count n k (fq468-outputs envs initst))
           :in-theory (e/d (fq468-ddr-fill-window fq468-ddr-fill-return-count fq468-after-clocks)
                           (fq468-outputs fq468-ddr-fill-clock fq468-ddr-fill-pin))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq468-g50-qualified-ddr-fill-clocks-issue-the-next-address-and-count-returns
           :in-theory (e/d (fq468-ddr-fill-window fq468-ddr-fill-return-count fq468-after-clocks
                            unsigned-byte-p integer-range-p)
                           (fq468-outputs fq468-ddr-fill-clock fq468-ddr-fill-pin))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-ddr-fill-return-offset-selects-the-row
  (let* ((offset (fq468-ddr-fill-return-offset row n k outs))
         (receive (fq468-after-clocks offset k)))
    (implies (and (natp n) (natp row) (< row (fq468-ddr-fill-return-count n k outs)))
             (and (natp offset) (< offset n)
                  (equal (fq468-ddr-fill-pin 'receive-seen receive outs) 1)
                  (equal (fq468-ddr-fill-return-count offset k outs) row))))
  :hints (("Goal"
           :induct (fq468-ddr-fill-return-offset row n k outs)
           :in-theory (e/d (fq468-ddr-fill-return-offset fq468-ddr-fill-return-count fq468-after-clocks)
                           (fq468-ddr-fill-pin))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

(local (defthm fq468-ddr-fill-window-splits-at-the-selected-clock
  (let ((selected (fq468-after-clocks prior k)))
    (implies (and (natp prior) (natp tail)
                  (fq468-ddr-fill-window (+ prior 1 tail) k envs outs))
             (and (fq468-ddr-fill-window prior k envs outs)
                  (fq468-ddr-fill-clock selected envs outs)
                  (fq468-ddr-fill-window tail (+ 2 selected) envs outs)
                  (equal (fq468-after-clocks tail (+ 2 selected))
                         (fq468-after-clocks (+ prior 1 tail) k)))))
  :hints (("Goal" :induct (fq468-after-clocks prior k)
           :in-theory (e/d (fq468-ddr-fill-window fq468-after-clocks) (fq468-ddr-fill-clock))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil))

; Use the final receive count of this fill to select a row on the actual
; ordered raw return history. No offset supplied by the caller is needed.
(defthm fq468-g50-completed-ddr-fill-selects-the-return-for-its-page-row
  (let* ((outs (fq468-outputs envs initst))
         (start (+ 2 k))
         (sealed (fq468-after-clocks n start))
         (row-time (fq468-ddr-fill-return-offset row n start outs))
         (receive (fq468-after-clocks row-time start))
         (tail (- (- n row-time) 1))
         (page (fq468-ddr-fill-pin 'page-seen receive outs)))
    (implies (and (natp n) (natp row)
                  (fq468-ddr-allocation-clock k envs outs)
                  (fq468-ddr-fill-window n start envs outs)
                  (equal (fq468-ddr-fill-pin 'received-seen sealed outs) (fq468-ddr-fill-pin 'size-seen sealed outs))
                  (< row (fq468-ddr-fill-pin 'size-seen sealed outs)))
             (and (natp row-time) (< row-time n)
                  (fq468-ddr-fill-window row-time start envs outs)
                  (fq468-ddr-fill-clock receive envs outs)
                  (equal (fq468-ddr-fill-pin 'receive-seen receive outs) 1)
                  (equal (fq468-ddr-fill-pin 'received-seen receive outs) row)
                  (fq468-ddr-fill-window tail (+ 2 receive) envs outs)
                  (equal (fq468-after-clocks tail (+ 2 receive)) sealed)
                  (equal (nth row (fq468-ddr-accepted-addresses row-time start outs))
                         (+ (* 128 page) row)))))
  :hints (("Goal"
           :use (fq468-g50-ddr-allocation-retains-the-page-and-clears-the-counters
                 (:instance fq468-g50-ddr-fill-count-is-the-number-of-accepted-returns (k (+ 2 k)))
                 (:instance fq468-ddr-fill-return-offset-selects-the-row (k (+ 2 k)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-ddr-fill-window-splits-at-the-selected-clock
                   (k (+ 2 k)) (outs (fq468-outputs envs initst))
                   (prior (fq468-ddr-fill-return-offset row n (+ 2 k) (fq468-outputs envs initst)))
                   (tail (- (- n (fq468-ddr-fill-return-offset row n (+ 2 k) (fq468-outputs envs initst))) 1)))
                 (:instance fq468-g50-ddr-fill-count-is-the-number-of-accepted-returns
                   (k (+ 2 k)) (n (fq468-ddr-fill-return-offset row n (+ 2 k) (fq468-outputs envs initst))))
                 (:instance fq468-g50-ddr-receive-counter-selects-the-issued-address-in-this-fill
                   (n (fq468-ddr-fill-return-offset row n (+ 2 k) (fq468-outputs envs initst)))))
           :in-theory (disable fq468-outputs fq468-after-clocks fq468-ddr-fill-window fq468-ddr-allocation-clock fq468-ddr-fill-clock
                               fq468-ddr-fill-pin fq468-ddr-fill-return-offset fq468-ddr-fill-return-count fq468-ddr-accepted-addresses nth)
           :do-not-induct t))
  :rule-classes nil)
