(in-package "SV")

(include-book "embedding-frame-buffer-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-projection-activation-final-beat (map k outs)
  (and (equal (fq468-frame-buffer-pin map 'weight-take k outs) 1)
       (equal (fq468-frame-buffer-pin map 'column k outs) 255)
       (equal (+ 1 (fq468-frame-buffer-pin map 'group k outs))
              (fq468-frame-buffer-pin map 'groups k outs))))

; During a loaded Q/K/V job the current column belongs to the saved operand.
; The read issued on an accepted beat prepares the next column or group.
(defund fq468-projection-activation-schedule-clock (map k live outs)
  (let* ((column (fq468-frame-buffer-pin map 'column k outs))
         (take (fq468-frame-buffer-pin map 'weight-take k outs))
         (read (fq468-frame-buffer-pin map 'read-seen k outs))
         (prefetch (and (equal take 1) (not (fq468-projection-activation-final-beat map k outs))))
         (next-column (if (equal take 1) (if (equal column 255) 0 (+ 1 column)) column)))
    (and (unsigned-byte-p 1 take)
         (if live
             (and (unsigned-byte-p 8 column)
                  (equal read (if prefetch 1 0))
                  (implies prefetch (equal (fq468-frame-buffer-pin map 'read-row-seen k outs) next-column))
                  (equal (fq468-frame-buffer-pin map 'column (+ 2 k) outs) next-column))
           (equal take 0)))))

(defun fq468-projection-activation-schedule-window (n map k live outs)
  (if (zp n)
      t
    (and (fq468-projection-activation-schedule-clock map k live outs)
         (fq468-projection-activation-schedule-window
          (1- n) map (+ 2 k) (and live (not (fq468-projection-activation-final-beat map k outs))) outs))))

(defund fq468-projection-activation-latest-read (age epoch map outs)
  (fq468-frame-buffer-latest-clock :read 1 nil age epoch map outs))

(defund fq468-projection-activation-latch-matches-column (age epoch map outs)
  (let* ((k (fq468-after-clocks age epoch))
         (read (fq468-projection-activation-latest-read age epoch map outs)))
    (and read
         (equal (fq468-frame-buffer-pin map 'read-row-seen read outs)
                (fq468-frame-buffer-pin map 'column k outs)))))

(defun fq468-projection-activation-admissions (n map k age outs)
  (if (zp n)
      nil
    (let ((rest (fq468-projection-activation-admissions (1- n) map (+ 2 k) (+ 1 age) outs)))
      (if (equal (fq468-frame-buffer-pin map 'weight-take k outs) 1)
          (cons (list age (fq468-frame-buffer-pin map 'column k outs)) rest)
        rest))))

(defun fq468-projection-activation-admissions-match-reads (records epoch map outs)
  (if (endp records)
      t
    (let* ((age (caar records))
           (column (cadar records))
           (k (fq468-after-clocks age epoch)))
      (and (natp age) (unsigned-byte-p 8 column)
           (equal (fq468-frame-buffer-pin map 'weight-take k outs) 1)
           (equal (fq468-frame-buffer-pin map 'column k outs) column)
           (fq468-projection-activation-latch-matches-column age epoch map outs)
           (fq468-projection-activation-admissions-match-reads (cdr records) epoch map outs)))))

(defthm fq468-projection-activation-prime-establishes-column-zero
  (let ((read (fq468-after-clocks age epoch)))
    (implies (and (natp age) (natp epoch)
                  (equal (fq468-frame-buffer-pin map 'read-seen read outs) 1)
                  (equal (fq468-frame-buffer-pin map 'read-row-seen read outs) 0)
                  (equal (fq468-frame-buffer-pin map 'column (+ 2 read) outs) 0))
             (fq468-projection-activation-latch-matches-column (+ 1 age) epoch map outs)))
  :hints (("Goal"
           :use ((:instance fq468-frame-buffer-latest-clock-extends-by-one-sample
                   (kind :read) (read-tag 1) (row nil) (n age) (k epoch)))
           :in-theory (e/d (fq468-projection-activation-latch-matches-column
                            fq468-projection-activation-latest-read fq468-frame-buffer-transfers)
                           (fq468-frame-buffer-pin fq468-frame-buffer-latest-clock fq468-after-clocks))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-projection-activation-prefetch-maintains-the-column
  (let ((k (fq468-after-clocks age epoch)))
    (implies (and (natp age) (natp epoch) live
                  (fq468-projection-activation-schedule-clock map k live outs)
                  (fq468-projection-activation-latch-matches-column age epoch map outs)
                  (not (fq468-projection-activation-final-beat map k outs)))
             (fq468-projection-activation-latch-matches-column (+ 1 age) epoch map outs)))
  :hints (("Goal"
           :use ((:instance fq468-frame-buffer-latest-clock-extends-by-one-sample
                   (kind :read) (read-tag 1) (row nil) (n age) (k epoch)))
           :in-theory (e/d (fq468-projection-activation-schedule-clock fq468-projection-activation-latch-matches-column
                            fq468-projection-activation-latest-read fq468-frame-buffer-transfers)
                           (fq468-projection-activation-final-beat fq468-frame-buffer-latest-clock
                            fq468-frame-buffer-pin fq468-after-clocks))
           :do-not-induct t))
  :rule-classes nil))

(local (defun fq468-projection-activation-schedule-induct (n map k age live outs)
  (if (zp n)
      (list k age live)
    (fq468-projection-activation-schedule-induct
     (1- n) map (+ 2 k) (+ 1 age) (and live (not (fq468-projection-activation-final-beat map k outs))) outs))))

(defthm fq468-projection-activation-admissions-use-their-column-read
  (implies (and (natp n) (natp age) (natp epoch) (equal k (fq468-after-clocks age epoch))
                (fq468-projection-activation-schedule-window n map k live outs)
                (implies live (fq468-projection-activation-latch-matches-column age epoch map outs)))
           (fq468-projection-activation-admissions-match-reads
            (fq468-projection-activation-admissions n map k age outs) epoch map outs))
  :hints (("Goal"
           :induct (fq468-projection-activation-schedule-induct n map k age live outs)
           :in-theory (e/d (fq468-projection-activation-admissions-match-reads fq468-projection-activation-admissions
                            fq468-projection-activation-schedule-window fq468-projection-activation-schedule-clock)
                           (fq468-projection-activation-latch-matches-column fq468-projection-activation-final-beat
                            fq468-frame-buffer-pin fq468-after-clocks unsigned-byte-p))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use fq468-projection-activation-prefetch-maintains-the-column :do-not-induct t))
  :rule-classes nil)
