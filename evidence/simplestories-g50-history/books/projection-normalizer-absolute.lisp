(in-package "SV")

(include-book "projection-normalizer-input" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; Observe job-relative indices and the frame terminal at the real sink.
(defund fq468-projection-normalizer-job-row (normalizer k outs)
  (list (fq468-projection-tile-pin 'input-row normalizer k outs)
        (logext 50 (fq468-projection-tile-pin 'input-raw normalizer k outs))
        (logext 8 (fq468-projection-tile-pin 'input-exponent normalizer k outs))
        (fq468-projection-tile-pin 'input-last normalizer k outs)))

(defun fq468-projection-normalizer-job-rows (n k normalizer outs)
  (if (zp n)
      nil
    (let* ((clock (+ k (* 2 (1- n))))
           (prior (fq468-projection-normalizer-job-rows (1- n) k normalizer outs)))
      (if (fq468-projection-normalizer-takes-row normalizer clock outs)
          (append prior (list (fq468-projection-normalizer-job-row normalizer clock outs)))
        prior))))

(defund fq468-projection-label-job-row (record base total)
  (let ((row (+ base (car record))))
    (list row (cadr record) (caddr record) (if (equal row (1- total)) 1 0))))

(defun fq468-projection-label-job-rows (records base total)
  (if (endp records)
      nil
    (cons (fq468-projection-label-job-row (car records) base total)
          (fq468-projection-label-job-rows (cdr records) base total))))

(defun fq468-projection-normalizer-group-label-window (n k base total engine wrapper normalizer outs)
  (if (zp n)
      t
    (let ((clock (+ k (* 2 (1- n)))))
      (and (fq468-projection-normalizer-group-label-window (1- n) k base total engine wrapper normalizer outs)
           (implies (fq468-projection-normalizer-takes-row normalizer clock outs)
                    (and (equal (fq468-projection-tile-pin 'row-base engine clock outs) base)
                         (equal (fq468-projection-tile-pin 'rows wrapper clock outs) total)))))))

(local (defthm fq468-projection-group-labeling-appends
  (equal (fq468-projection-label-job-rows (append left right) base total)
         (append (fq468-projection-label-job-rows left base total)
                 (fq468-projection-label-job-rows right base total)))))

(local (defthm fq468-projection-one-normalizer-row-has-the-job-label
  (implies (and (natp base) (posp total)
                (fq468-projection-normalizer-takes-row normalizer k outs)
                (equal (fq468-projection-tile-pin 'row-base engine k outs) base)
                (equal (fq468-projection-tile-pin 'rows wrapper k outs) total)
                (fq468-projection-normalizer-input-clock wrapper normalizer datapath k outs)
                (fq468-projection-result-wrapper-clock engine wrapper k outs))
           (equal (fq468-projection-normalizer-job-row normalizer k outs)
                  (fq468-projection-label-job-row
                   (fq468-projection-normalizer-observed-row engine normalizer k outs) base total)))
  :hints (("Goal" :use (fq468-projection-normalizer-accepts-the-exact-wrapper-result)
           :in-theory (e/d (fq468-projection-normalizer-job-row fq468-projection-label-job-row
                            fq468-projection-normalizer-observed-row fq468-projection-normalizer-input-clock
                            unsigned-byte-p integer-range-p)
                           (logext loghead))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-projection-normalizer-keeps-the-absolute-job-labels
  (implies (and (natp n) (natp base) (posp total)
                (fq468-projection-normalizer-input-window n k wrapper normalizer datapath outs)
                (fq468-projection-wrapper-result-window n k engine wrapper outs)
                (fq468-projection-normalizer-group-label-window n k base total engine wrapper normalizer outs))
           (equal (fq468-projection-normalizer-job-rows n k normalizer outs)
                  (fq468-projection-label-job-rows
                   (fq468-projection-normalizer-observed-rows n k engine normalizer outs) base total)))
  :hints (("Goal" :induct (fq468-projection-normalizer-job-rows n k normalizer outs))
          ("Subgoal *1/2"
           :use ((:instance fq468-projection-one-normalizer-row-has-the-job-label (k (+ k (* 2 (1- n))))))))
  :rule-classes nil)

(defthm fq468-projection-normalizer-job-rows-split-at-a-sample
  (implies (and (natp before) (natp after) (natp k))
           (equal (fq468-projection-normalizer-job-rows (+ before after) k normalizer outs)
                  (append (fq468-projection-normalizer-job-rows before k normalizer outs)
                          (fq468-projection-normalizer-job-rows after (+ k (* 2 before)) normalizer outs))))
  :hints (("Goal" :induct (fq468-projection-normalizer-job-rows after (+ k (* 2 before)) normalizer outs))))

; Outside a result-producing interval, the same wrapper/normalizer contact
; still applies. A guarded stale engine offer cannot add a row to the frame.
(defun fq468-projection-normalizer-gap-window (n k engine wrapper normalizer datapath outs)
  (if (zp n)
      t
    (let ((clock (+ k (* 2 (1- n)))))
      (and (fq468-projection-normalizer-gap-window (1- n) k engine wrapper normalizer datapath outs)
           (fq468-projection-normalizer-input-clock wrapper normalizer datapath clock outs)
           (fq468-projection-result-wrapper-clock engine wrapper clock outs)
           (or (not (equal (fq468-projection-tile-pin 'phase wrapper clock outs) 3))
               (not (equal (fq468-projection-tile-pin 'result-valid engine clock outs) 1)))))))

(local (defthm fq468-projection-normalizer-gap-sample-has-no-row
  (implies (and (fq468-projection-normalizer-input-clock wrapper normalizer datapath k outs)
                (fq468-projection-result-wrapper-clock engine wrapper k outs)
                (or (not (equal (fq468-projection-tile-pin 'phase wrapper k outs) 3))
                    (not (equal (fq468-projection-tile-pin 'result-valid engine k outs) 1))))
           (not (fq468-projection-normalizer-takes-row normalizer k outs)))
  :hints (("Goal" :use (fq468-projection-normalizer-accepts-the-exact-wrapper-result)
           :in-theory (enable fq468-projection-result-wrapper-clock fq468-projection-wrapper-takes-result)
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-projection-normalizer-gap-produces-no-job-row
  (implies (and (natp n) (fq468-projection-normalizer-gap-window n k engine wrapper normalizer datapath outs))
           (equal (fq468-projection-normalizer-job-rows n k normalizer outs) nil))
  :hints (("Goal" :induct (fq468-projection-normalizer-gap-window n k engine wrapper normalizer datapath outs))
          ("Subgoal *1/2"
           :use ((:instance fq468-projection-normalizer-gap-sample-has-no-row (k (+ k (* 2 (1- n))))))))
  :rule-classes nil)
