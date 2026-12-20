(in-package "SV")

(include-book "projection-activation-frame" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-projection-activation-reader-clock (map k outs)
  (equal (fq468-frame-buffer-pin map 'saved-word-seen (+ 2 k) outs)
         (if (fq468-frame-buffer-transfers :read 1 nil map k outs)
             (fq468-projection-activation-cell (fq468-frame-buffer-pin map 'read-row-seen k outs) map k outs)
           (fq468-frame-buffer-pin map 'saved-word-seen k outs))))

(defun fq468-projection-activation-reader-window (n map k outs)
  (if (zp n)
      t
    (and (fq468-projection-activation-reader-clock map k outs)
         (fq468-projection-activation-reader-window (1- n) map (+ 2 k) outs))))

(local (defthm fq468-projection-activation-latch-contains-the-most-recent-read
  (let ((read (fq468-projection-activation-latest-read n k map outs)))
    (implies (and (natp n) (natp k) (fq468-projection-activation-reader-window n map k outs))
             (equal (fq468-frame-buffer-pin map 'saved-word-seen (fq468-after-clocks n k) outs)
                    (if read
                        (fq468-projection-activation-cell (fq468-frame-buffer-pin map 'read-row-seen read outs)
                         map read outs)
                      (fq468-frame-buffer-pin map 'saved-word-seen k outs)))))
  :hints (("Goal"
           :induct (fq468-projection-activation-reader-window n map k outs)
           :in-theory (e/d (fq468-projection-activation-reader-window fq468-projection-activation-reader-clock
                            fq468-projection-activation-latest-read fq468-frame-buffer-latest-clock
                            fq468-after-clocks)
                           (fq468-frame-buffer-pin fq468-frame-buffer-transfers fq468-projection-activation-cell))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil))

; Read selection is chronological, so the load prefix stops before the
; read edge. Priming column zero can coincide with the write to column 255.
(defund fq468-projection-activation-read-has-a-loaded-column (age column epoch map frame outs)
  (let* ((read (fq468-projection-activation-latest-read age epoch map outs))
         (prefix (/ (- read epoch) 2)))
    (and (natp prefix) (< column (fq468-projection-activation-load-count prefix map epoch outs))
         (fq468-projection-activation-load-window prefix map epoch 0 frame outs)
         (fq468-projection-activation-cell-window prefix column map epoch outs)
         (fq468-projection-activation-reader-window age map epoch outs))))

(local (defthm fq468-projection-read-clock-matches-its-load-prefix
  (implies (and (natp epoch) (natp read) (natp (/ (- read epoch) 2)))
           (equal (fq468-after-clocks (/ (- read epoch) 2) epoch) read))
  :hints (("Goal" :in-theory (disable fq468-after-clocks)))))

(defthm fq468-projection-activation-prefetch-supplies-the-loaded-model-word
  (let* ((k (fq468-after-clocks age epoch))
         (column (fq468-frame-buffer-pin map 'column k outs)))
    (implies (and (natp age) (natp epoch) (unsigned-byte-p 8 column)
                  (fq468-projection-activation-latch-matches-column age epoch map outs)
                  (fq468-projection-activation-read-has-a-loaded-column age column epoch map frame outs))
             (equal (fq468-frame-buffer-pin map 'saved-word-seen k outs)
                    (loghead 16 (nth column frame)))))
  :hints (("Goal"
           :use ((:instance fq468-projection-activation-latch-contains-the-most-recent-read (n age) (k epoch))
                 (:instance fq468-frame-buffer-latest-clock-selects-an-observed-transfer
                   (kind :read) (read-tag 1) (row nil) (n age) (k epoch))
                 (:instance fq468-projection-load-prefix-initializes-an-accepted-column
                   (column (fq468-frame-buffer-pin map 'column (fq468-after-clocks age epoch) outs))
                   (n (/ (- (fq468-projection-activation-latest-read age epoch map outs) epoch) 2))))
           :in-theory (e/d (fq468-projection-activation-latch-matches-column fq468-projection-activation-latest-read
                            fq468-projection-activation-read-has-a-loaded-column)
                           (fq468-after-clocks fq468-frame-buffer-latest-clock fq468-frame-buffer-pin
                            fq468-frame-buffer-transfers fq468-projection-activation-cell
                            fq468-projection-activation-load-count fq468-projection-activation-load-window
                            fq468-projection-activation-cell-window fq468-projection-activation-reader-window
                            unsigned-byte-p loghead nth))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-projection-admissions-have-loaded-columns (records epoch map frame outs)
  (if (endp records)
      t
    (and (fq468-projection-activation-read-has-a-loaded-column (caar records) (cadar records) epoch map frame outs)
         (fq468-projection-admissions-have-loaded-columns (cdr records) epoch map frame outs))))

(defun fq468-projection-admissions-use-model-words (records epoch map frame outs)
  (if (endp records)
      t
    (let* ((age (caar records))
           (column (cadar records))
           (k (fq468-after-clocks age epoch)))
      (and (equal (fq468-frame-buffer-pin map 'weight-take k outs) 1)
           (equal (fq468-frame-buffer-pin map 'column k outs) column)
           (equal (fq468-frame-buffer-pin map 'saved-word-seen k outs) (loghead 16 (nth column frame)))
           (fq468-projection-admissions-use-model-words (cdr records) epoch map frame outs)))))

(defthm fq468-projection-ordered-admissions-carry-the-loaded-frame
  (implies (and (natp epoch) (fq468-projection-activation-admissions-match-reads records epoch map outs)
                (fq468-projection-admissions-have-loaded-columns records epoch map frame outs))
           (fq468-projection-admissions-use-model-words records epoch map frame outs))
  :hints (("Goal"
           :induct (fq468-projection-admissions-have-loaded-columns records epoch map frame outs)
           :in-theory (e/d (fq468-projection-activation-admissions-match-reads
                            fq468-projection-admissions-have-loaded-columns fq468-projection-admissions-use-model-words)
                           (fq468-projection-activation-read-has-a-loaded-column
                            fq468-projection-activation-latch-matches-column fq468-after-clocks
                            fq468-frame-buffer-pin unsigned-byte-p loghead nth))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-projection-activation-prefetch-supplies-the-loaded-model-word (age (caar records))))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-projection-surviving-qkv-job-admissions-use-the-model-rms-frame
  (let* ((first (fq468-after-clocks age epoch))
         (records (fq468-projection-activation-admissions clocks map first age outs))
         (frame (cdr (acl2::ssv-rms-norm (acl2::ssv-embedding token image) image))))
    (implies (and (natp clocks) (natp age) (natp epoch)
                  (fq468-projection-activation-latch-matches-column age epoch map outs)
                  (fq468-projection-activation-schedule-window clocks map first t outs)
                  (fq468-projection-admissions-have-loaded-columns records epoch map frame outs))
             (fq468-projection-admissions-use-model-words records epoch map frame outs)))
  :hints (("Goal"
           :use ((:instance fq468-projection-activation-admissions-use-their-column-read
                   (n clocks) (k (fq468-after-clocks age epoch)) (live t))
                 (:instance fq468-projection-ordered-admissions-carry-the-loaded-frame
                   (records (fq468-projection-activation-admissions clocks map (fq468-after-clocks age epoch) age outs))
                   (frame (cdr (acl2::ssv-rms-norm (acl2::ssv-embedding token image) image)))))
           :in-theory (disable acl2::ssv-rms-norm acl2::ssv-embedding fq468-after-clocks
                               fq468-projection-activation-admissions fq468-projection-activation-latch-matches-column
                               fq468-projection-activation-schedule-window fq468-projection-activation-admissions-match-reads
                               fq468-projection-admissions-have-loaded-columns fq468-projection-admissions-use-model-words)
           :do-not-induct t))
  :rule-classes nil)
