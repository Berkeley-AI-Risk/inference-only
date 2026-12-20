(in-package "SV")

(include-book "projection-postscale-results" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-projection-wrapper-takes-result (wrapper k outs)
  (and (equal (fq468-projection-tile-pin 'result-valid wrapper k outs) 1)
       (equal (fq468-projection-tile-pin 'result-ready wrapper k outs) 1)))

; Both sides of this seam use one guard. Model it using the original
; engine offer, parent expected row, and independently pinned group end.
(defund fq468-projection-result-wrapper-clock (engine wrapper k outs)
  (let* ((ev (equal (fq468-projection-tile-pin 'result-valid engine k outs) 1))
         (row (fq468-projection-tile-pin 'result-row engine k outs))
         (phase (fq468-projection-tile-pin 'phase wrapper k outs))
         (total (fq468-projection-tile-pin 'rows wrapper k outs))
         (expected (fq468-projection-tile-pin 'expected-row wrapper k outs))
         (group-last (fq468-projection-tile-pin 'group-last-row wrapper k outs))
         (mismatch (and ev (or (not (equal phase 3))
                               (not (equal row expected))
                               (<= total row)
                               (not (equal (fq468-projection-tile-pin 'result-last engine k outs)
                                           (if (equal row group-last) 1 0))))))
         (gate (and (equal phase 3) (not mismatch)
                    (equal (fq468-projection-tile-pin 'integrated-fail wrapper k outs) 0)
                    (equal (fq468-projection-tile-pin 'clear wrapper k outs) 0)))
         (present (and ev gate)))
    (and (equal (fq468-projection-tile-pin 'result-error wrapper k outs) (if mismatch 1 0))
         (equal (fq468-projection-tile-pin 'result-valid wrapper k outs) (if present 1 0))
         (equal (fq468-projection-tile-pin 'result-ready engine k outs)
                (if (and gate (equal (fq468-projection-tile-pin 'result-ready wrapper k outs) 1)) 1 0))
         (equal (fq468-projection-tile-pin 'result-row wrapper k outs) row)
         (equal (fq468-projection-tile-pin 'result-raw wrapper k outs)
                (if present (fq468-projection-tile-pin 'result-raw engine k outs) 0))
         (equal (fq468-projection-tile-pin 'result-exponent wrapper k outs)
                (if present (fq468-projection-tile-pin 'result-exponent engine k outs) 0))
         (implies (posp total)
                  (equal (fq468-projection-tile-pin 'result-last wrapper k outs)
                         (if (equal row (1- total)) 1 0))))))

(defund fq468-projection-result-wrapper-record (engine wrapper k outs)
  (list (- (fq468-projection-tile-pin 'result-row wrapper k outs)
           (fq468-projection-tile-pin 'row-base engine k outs))
        (logext 50 (fq468-projection-tile-pin 'result-raw wrapper k outs))
        (logext 8 (fq468-projection-tile-pin 'result-exponent wrapper k outs))))

(defthm fq468-projection-wrapper-and-engine-transfer-the-same-result
  (implies (fq468-projection-result-wrapper-clock engine wrapper k outs)
           (and (equal (fq468-projection-wrapper-takes-result wrapper k outs)
                       (fq468-projection-scale-takes-result engine k outs))
                (implies (fq468-projection-wrapper-takes-result wrapper k outs)
                         (equal (fq468-projection-result-wrapper-record engine wrapper k outs)
                                (fq468-projection-scale-output-record engine k outs)))))
  :hints (("Goal"
           :in-theory (e/d (fq468-projection-result-wrapper-clock fq468-projection-wrapper-takes-result
                            fq468-projection-scale-takes-result fq468-projection-result-wrapper-record
                            fq468-projection-scale-output-record)
                           (logext))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-projection-wrapper-authorizes-the-expected-in-range-result
  (let ((row (fq468-projection-tile-pin 'result-row wrapper k outs)))
    (implies (and (fq468-projection-result-wrapper-clock engine wrapper k outs)
                  (fq468-projection-wrapper-takes-result wrapper k outs))
             (and (equal row (fq468-projection-tile-pin 'expected-row wrapper k outs))
                  (< row (fq468-projection-tile-pin 'rows wrapper k outs))
                  (equal (fq468-projection-tile-pin 'result-last engine k outs)
                         (if (equal row (fq468-projection-tile-pin 'group-last-row wrapper k outs)) 1 0))
                  (equal (fq468-projection-tile-pin 'integrated-fail wrapper k outs) 0)
                  (equal (fq468-projection-tile-pin 'clear wrapper k outs) 0))))
  :hints (("Goal" :in-theory (enable fq468-projection-result-wrapper-clock
                                    fq468-projection-wrapper-takes-result)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-projection-wrapper-admits-a-live-ordered-offer
  (let ((row (fq468-projection-tile-pin 'result-row engine k outs)))
    (implies (and (fq468-projection-result-wrapper-clock engine wrapper k outs)
                  (equal (fq468-projection-tile-pin 'result-valid engine k outs) 1)
                  (equal (fq468-projection-tile-pin 'phase wrapper k outs) 3)
                  (equal (fq468-projection-tile-pin 'integrated-fail wrapper k outs) 0)
                  (equal (fq468-projection-tile-pin 'clear wrapper k outs) 0)
                  (equal row (fq468-projection-tile-pin 'expected-row wrapper k outs))
                  (< row (fq468-projection-tile-pin 'rows wrapper k outs))
                  (equal (fq468-projection-tile-pin 'result-last engine k outs)
                         (if (equal row (fq468-projection-tile-pin 'group-last-row wrapper k outs)) 1 0)))
             (and (equal (fq468-projection-tile-pin 'result-error wrapper k outs) 0)
                  (equal (fq468-projection-tile-pin 'result-valid wrapper k outs) 1)
                  (equal (fq468-projection-tile-pin 'result-ready engine k outs)
                         (if (equal (fq468-projection-tile-pin 'result-ready wrapper k outs) 1) 1 0)))))
  :hints (("Goal" :in-theory (enable fq468-projection-result-wrapper-clock)
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-projection-wrapper-result-window (n k engine wrapper outs)
  (if (zp n)
      t
    (and (fq468-projection-wrapper-result-window (1- n) k engine wrapper outs)
         (fq468-projection-result-wrapper-clock engine wrapper (+ k (* 2 (1- n))) outs))))

(defun fq468-projection-wrapper-observed-results (n k engine wrapper outs)
  (if (zp n)
      nil
    (let* ((clock (+ k (* 2 (1- n))))
           (prior (fq468-projection-wrapper-observed-results (1- n) k engine wrapper outs)))
      (if (fq468-projection-wrapper-takes-result wrapper clock outs)
          (append prior (list (fq468-projection-result-wrapper-record engine wrapper clock outs)))
        prior))))

(defthm fq468-projection-wrapper-publishes-the-same-ordered-result-records
  (implies (and (natp n) (fq468-projection-wrapper-result-window n k engine wrapper outs))
           (equal (fq468-projection-wrapper-observed-results n k engine wrapper outs)
                  (fq468-projection-scale-observed-results n k engine outs)))
  :hints (("Goal" :induct (fq468-projection-wrapper-result-window n k engine wrapper outs))
          ("Subgoal *1/2"
           :use ((:instance fq468-projection-wrapper-and-engine-transfer-the-same-result
                            (k (+ k (* 2 (1- n))))))))
  :rule-classes nil)

(defun fq468-projection-wrapper-result-counter-window (n k wrapper outs)
  (if (zp n)
      t
    (let* ((clock (+ k (* 2 (1- n))))
           (next (+ 2 clock)))
      (and (fq468-projection-wrapper-result-counter-window (1- n) k wrapper outs)
           (equal (fq468-projection-tile-pin 'expected-row wrapper next outs)
                  (+ (fq468-projection-tile-pin 'expected-row wrapper clock outs)
                     (if (fq468-projection-wrapper-takes-result wrapper clock outs) 1 0)))))))

(defthm fq468-projection-wrapper-expected-row-follows-its-accepted-count
  (implies (and (natp k) (natp n)
                (natp (fq468-projection-tile-pin 'expected-row wrapper k outs))
                (fq468-projection-wrapper-result-counter-window n k wrapper outs)
                (fq468-projection-wrapper-result-window n k engine wrapper outs))
           (equal (fq468-projection-tile-pin 'expected-row wrapper (+ k (* 2 n)) outs)
                  (+ (fq468-projection-tile-pin 'expected-row wrapper k outs)
                     (len (fq468-projection-scale-observed-results n k engine outs)))))
  :hints (("Goal" :induct (fq468-projection-wrapper-result-counter-window n k wrapper outs))
          ("Subgoal *1/2"
           :use ((:instance fq468-projection-wrapper-and-engine-transfer-the-same-result
                            (k (+ k (* 2 (1- n))))))))
  :rule-classes nil)
