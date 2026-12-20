(in-package "SV")

(include-book "projection-group-operands" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-column-records" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local
 (defun fq468-projection-calendar-offset-induct (n offset k age)
   (if (or (zp n) (zp offset))
       (list k age)
     (fq468-projection-calendar-offset-induct (1- n) (1- offset) (+ 2 k) (+ 1 age)))))

(defthm fq468-projection-calendar-lists-every-accepted-physical-column-clock
  (let ((sample (+ k (* 2 offset))))
    (implies (and (natp n) (natp offset) (< offset n) (natp k) (natp age)
                  (equal (fq468-frame-buffer-pin map 'weight-take sample outs) 1))
             (member-equal (list (+ age offset) (fq468-frame-buffer-pin map 'column sample outs))
                           (fq468-projection-activation-admissions n map k age outs))))
  :hints (("Goal"
           :induct (fq468-projection-calendar-offset-induct n offset k age)
           :in-theory (e/d (fq468-projection-activation-admissions)
                           (fq468-frame-buffer-pin))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :expand ((fq468-projection-activation-admissions n map k age outs))
           :do-not-induct t)
          ("Subgoal *1/1"
           :expand ((fq468-projection-activation-admissions n map k age outs))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq468-two-field-calendar-entry-has-its-admitted-age-and-column
   (implies (equal (list age column) entry)
            (and (equal (car entry) age) (equal (cadr entry) column)))
   :rule-classes nil))

(local
 (defthm fq468-projection-calendar-member-selects-its-physical-model-operands
   (let ((clock (fq468-after-clocks age epoch)))
     (implies (and (member-equal (list age column) records)
                   (fq468-projection-admissions-use-model-words records epoch map frame outs)
                   (fq468-projection-group-matches-stripes records first group packed epoch map outs))
              (and (natp column) (< column 256)
                   (equal (fq468-frame-buffer-pin map 'saved-word-seen clock outs)
                          (loghead 16 (nth column frame)))
                   (equal (fq468-frame-buffer-pin map 'weight-word-seen clock outs)
                          (acl2::ssv-stripe packed column)))))
   :hints (("Goal"
            :induct (fq468-projection-group-matches-stripes records first group packed epoch map outs)
            :in-theory (e/d (fq468-projection-group-matches-stripes fq468-projection-admissions-use-model-words)
                            (fq468-frame-buffer-pin fq468-after-clocks acl2::ssv-stripe nth loghead))
            :do-not '(generalize eliminate-destructors))
           ("Subgoal *1/2"
            :use ((:instance fq468-two-field-calendar-entry-has-its-admitted-age-and-column
                             (entry (car records))))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-projection-loaded-encoding-decodes-to-the-signed-coordinate
   (implies (and (natp column) (< column (len frame)) (fq468-projection-a16-list-p frame))
            (equal (logext 16 (loghead 16 (nth column frame))) (nth column frame)))
   :hints (("Goal" :induct (nth column frame)
            :in-theory (e/d (nth fq468-projection-a16-list-p bitops::cancel-loghead-under-logext
                             acl2::logext-identity)
                            (logext loghead))))))

(local
 (defun fq468-projection-stripe-index-induct (offset start)
   (if (zp offset)
       start
     (fq468-projection-stripe-index-induct (1- offset) (+ 1 start)))))

(local
 (defthm fq468-projection-nth-column-selects-the-reference-stripe
   (implies (and (natp offset) (natp start) (< (+ start offset) 256))
            (equal (nth offset (acl2::ssv-stripes-from packed start))
                   (acl2::ssv-stripe packed (+ start offset))))
   :hints (("Goal" :induct (fq468-projection-stripe-index-induct offset start)
            :in-theory (e/d (nth acl2::ssv-stripes-from) (acl2::ssv-stripe))
            :do-not '(generalize eliminate-destructors)))))

(local
 (defthm fq468-projection-parent-clock-index-is-the-accepted-rank
   (let* ((clock (+ k (* 2 age)))
          (rank (fq468-projection-column-rank age k map outs)))
     (implies (and (natp n) (natp k) (natp age) (< age n)
                   (fq468-projection-columns-have-rank 0 256 map adapter engine k outs)
                   (fq468-projection-column-window n k map adapter engine tile outs)
                   (fq468-projection-parent-takes-column map clock outs))
              (and (< rank 256)
                   (equal (fq468-frame-buffer-pin map 'column clock outs) rank))))
   :hints (("Goal"
            :use ((:instance fq468-projection-column-window-covers-shorter-prefixes
                             (earlier age) (parent map))
                  (:instance fq468-projection-column-window-covers-an-earlier-clock
                             (earlier age) (parent map))
                  (:instance fq468-projection-column-cursors-follow-the-same-accepted-rank
                             (n age) (columns 256) (parent map)))
            :in-theory (e/d (fq468-projection-columns-have-rank fq468-projection-column-clock
                             fq468-projection-parent-column fq468-projection-tile-pin fq468-frame-buffer-pin)
                            (fq468-projection-columns-open fq468-projection-column-window
                             fq468-projection-column-rank fq468-projection-parent-takes-column
                             fq468-projection-engine-phase lhs-eval-zx nth))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-projection-observed-calendar-supplies-one-ranked-operand-clock
   (let ((records (fq468-projection-activation-admissions n map k 0 outs))
         (stripes (acl2::ssv-stripes-from packed 0)))
     (implies (and (natp n) (natp k) (natp age) (< age n)
                   (equal (len frame) 256) (fq468-projection-a16-list-p frame)
                   (equal (len stripes) 256)
                   (fq468-projection-columns-have-rank 0 256 map adapter engine k outs)
                   (fq468-projection-column-window n k map adapter engine tile outs)
                   (fq468-projection-admissions-use-model-words records k map frame outs)
                   (fq468-projection-group-matches-stripes records 0 group packed k map outs))
              (fq468-projection-parent-operand-clock age k map frame stripes outs)))
   :hints (("Goal"
            :use (fq468-projection-parent-clock-index-is-the-accepted-rank
                  (:instance fq468-projection-calendar-lists-every-accepted-physical-column-clock
                             (age 0) (offset age))
                  (:instance fq468-projection-calendar-member-selects-its-physical-model-operands
                             (records (fq468-projection-activation-admissions n map k 0 outs))
                             (column (fq468-frame-buffer-pin map 'column (+ k (* 2 age)) outs))
                             (first 0) (epoch k))
                  (:instance fq468-frame-buffer-sample-offset-is-linear (n age)))
            :in-theory (e/d (fq468-projection-parent-operand-clock fq468-projection-parent-takes-column
                             fq468-projection-tile-pin fq468-frame-buffer-pin)
                            (fq468-after-clocks fq468-projection-activation-admissions lhs-eval-zx
                             fq468-projection-columns-have-rank fq468-projection-column-window
                             fq468-projection-column-rank fq468-projection-a16-list-p
                             acl2::ssv-stripes-from acl2::ssv-stripe loghead logext nth))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-projection-observed-calendar-supplies-the-ranked-operand-window
  (let ((records (fq468-projection-activation-admissions n map k 0 outs))
        (stripes (acl2::ssv-stripes-from packed 0)))
    (implies (and (natp n) (natp prefix) (<= prefix n) (natp k)
                  (equal (len frame) 256) (fq468-projection-a16-list-p frame)
                  (equal (len stripes) 256)
                  (fq468-projection-columns-have-rank 0 256 map adapter engine k outs)
                  (fq468-projection-column-window n k map adapter engine tile outs)
                  (fq468-projection-admissions-use-model-words records k map frame outs)
                  (fq468-projection-group-matches-stripes records 0 group packed k map outs))
             (fq468-projection-parent-operand-window prefix k map frame stripes outs)))
  :hints (("Goal"
           :induct (fq468-projection-parent-operand-window prefix k map frame
                                                          (acl2::ssv-stripes-from packed 0) outs)
           :in-theory (e/d (fq468-projection-parent-operand-window)
                           (fq468-projection-parent-operand-clock fq468-projection-activation-admissions
                            fq468-projection-column-window fq468-projection-columns-have-rank
                            fq468-projection-a16-list-p fq468-projection-admissions-use-model-words
                            fq468-projection-group-matches-stripes acl2::ssv-stripes-from))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-projection-observed-calendar-supplies-one-ranked-operand-clock
                            (age (1- prefix))))
           :do-not-induct t))
  :rule-classes nil)
