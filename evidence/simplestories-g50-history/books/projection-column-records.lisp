(in-package "SV")

(include-book "projection-column-cursor" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(defund fq468-projection-parent-column-record (age k parent outs)
  (let ((clock (+ k (* 2 age))))
    (and (fq468-projection-parent-takes-column parent clock outs)
         (list (logext 16 (fq468-projection-tile-pin 'saved-word-seen parent clock outs))
               (fq468-projection-tile-pin 'weight-word-seen parent clock outs)
               (equal (fq468-projection-column-rank age k parent outs) 0)))))

(defun fq468-projection-parent-column-records (n k parent outs)
  (if (zp n)
      nil
    (let* ((prior (fq468-projection-parent-column-records (1- n) k parent outs))
           (record (fq468-projection-parent-column-record (1- n) k parent outs)))
      (if record (cons record prior) prior))))

(local (in-theory
        (disable fq468-projection-tile-input ftl-field-functions ftl-first ftl-accept
                 fq468-projection-column-rank logext)))

(local (defthm fq468-projection-delayed-row-record-is-the-ranked-parent-record
  (let ((source (- age (+ row 2))))
    (implies (and (natp n) (natp age) (< age n) (natp k) (natp row) (posp columns)
                  (fq468-projection-columns-have-rank 0 columns parent adapter engine k outs)
                  (fq468-projection-column-window n k parent adapter engine tile outs))
             (equal (fq468-projection-row-delayed-admission age k row tile parent outs)
                    (and (natp source) (fq468-projection-parent-column-record source k parent outs)))))
  :hints (("Goal"
           :use ((:instance fq468-projection-column-window-covers-shorter-prefixes
                            (earlier (- age (+ row 2))))
                 (:instance fq468-projection-column-window-covers-an-earlier-clock
                            (earlier (- age (+ row 2))))
                 (:instance fq468-projection-tile-takes-each-parent-column-with-the-exact-first-and-last
                            (n (- age (+ row 2)))))
           :in-theory (e/d (fq468-projection-row-delayed-admission fq468-projection-parent-column-record)
                           (fq468-projection-column-window))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-parent-records-add-one-sample
  (let ((record (fq468-projection-parent-column-record age k parent outs))
        (prior (fq468-projection-parent-column-records age k parent outs)))
    (implies (natp age)
             (equal (fq468-projection-parent-column-records (+ 1 age) k parent outs)
                    (if record (cons record prior) prior))))
  :hints (("Goal" :expand ((fq468-projection-parent-column-records (+ 1 age) k parent outs))))
  :rule-classes nil))

(local (defthm fq468-projection-parent-record-prefix-shifts-by-the-row-delay
  (let* ((age (- n (+ row 3)))
         (prior (fq468-projection-parent-column-records (nfix age) k parent outs))
         (record (and (natp age) (fq468-projection-parent-column-record age k parent outs))))
    (implies (and (natp n) (natp row))
             (equal (fq468-projection-parent-column-records (nfix (- n (+ row 2))) k parent outs)
                    (if record (cons record prior) prior))))
  :hints (("Goal" :cases ((< n (+ row 3)))
           :use ((:instance fq468-projection-parent-records-add-one-sample (age (- n (+ row 3)))))
           :in-theory (e/d (nfix)
                           (fq468-projection-parent-column-records))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-projection-delayed-row-admissions-are-the-parent-column-records
  (implies (and (natp n) (natp k) (natp row) (posp columns)
                (fq468-projection-columns-have-rank 0 columns parent adapter engine k outs)
                (fq468-projection-column-window n k parent adapter engine tile outs))
           (equal (fq468-projection-row-admitted-effects n k row tile parent outs)
                  (fq468-projection-parent-column-records (nfix (- n (+ row 2))) k parent outs)))
  :hints (("Goal" :induct (fq468-projection-row-admitted-effects n k row tile parent outs))
          ("Subgoal *1/2"
           :use ((:instance fq468-projection-delayed-row-record-is-the-ranked-parent-record
                            (age (1- n)))
                 fq468-projection-parent-record-prefix-shifts-by-the-row-delay))
          ("Subgoal *1/3"
           :use ((:instance fq468-projection-delayed-row-record-is-the-ranked-parent-record
                            (age (1- n)))
                 fq468-projection-parent-record-prefix-shifts-by-the-row-delay)))
  :rule-classes nil)

; The fixed-image stripe and activation-load proofs provide these two word
; contacts at the very same accepted parent rank.
(defund fq468-projection-parent-operand-clock (age k parent xs stripes outs)
  (let ((clock (+ k (* 2 age)))
        (rank (fq468-projection-column-rank age k parent outs)))
    (implies (fq468-projection-parent-takes-column parent clock outs)
             (and (< rank (len xs)) (< rank (len stripes))
                  (equal (logext 16 (fq468-projection-tile-pin 'saved-word-seen parent clock outs))
                         (nth rank xs))
                  (equal (fq468-projection-tile-pin 'weight-word-seen parent clock outs)
                         (nth rank stripes))))))

(defun fq468-projection-parent-operand-window (n k parent xs stripes outs)
  (if (zp n)
      t
    (and (fq468-projection-parent-operand-window (1- n) k parent xs stripes outs)
         (fq468-projection-parent-operand-clock (1- n) k parent xs stripes outs))))

(local (defthm fq468-projection-column-rank-is-natural
  (natp (fq468-projection-column-rank n k parent outs))
  :hints (("Goal" :in-theory (enable fq468-projection-column-rank)))
  :rule-classes :type-prescription))

(local (defthm fq468-projection-take-the-next-column
  (implies (and (natp rank) (< rank (len xs)))
           (equal (take (+ 1 rank) xs)
                  (append (take rank xs) (list (nth rank xs)))))
  :hints (("Goal" :induct (nth rank xs)))))

(local (defthm fq468-projection-reference-adds-the-last-column
  (implies (and (true-listp xs) (true-listp stripes) (equal (len xs) (len stripes)))
           (equal (fq468-projection-column-effects (append xs (list x)) (append stripes (list w)) first)
                  (cons (list x w (and (not (consp xs)) first))
                        (fq468-projection-column-effects xs stripes first))))
  :hints (("Goal" :induct (fq468-projection-column-effects xs stripes first)))))

(defthm fq468-projection-parent-records-are-the-ranked-model-prefix
  (let ((rank (fq468-projection-column-rank n k parent outs)))
    (implies (and (natp n) (fq468-projection-parent-operand-window n k parent xs stripes outs))
             (and (<= rank (len xs)) (<= rank (len stripes))
                  (equal (fq468-projection-parent-column-records n k parent outs)
                         (fq468-projection-column-effects (take rank xs) (take rank stripes) t)))))
  :hints (("Goal" :induct (fq468-projection-parent-column-records n k parent outs))
          ("Subgoal *1/2"
           :in-theory (enable fq468-projection-parent-column-record fq468-projection-parent-operand-clock)
           :use ((:instance fq468-projection-column-rank-adds-the-next-acceptance (n (1- n))))
           :expand ((fq468-projection-column-rank n k parent outs)))
          ("Subgoal *1/3"
           :in-theory (enable fq468-projection-parent-column-record fq468-projection-parent-operand-clock)
           :use ((:instance fq468-projection-column-rank-adds-the-next-acceptance (n (1- n))))
           :expand ((fq468-projection-column-rank n k parent outs)))
          ("Subgoal *1/1" :expand ((fq468-projection-column-rank n k parent outs)
                                    (fq468-projection-column-rank 0 k parent outs)))))

(defthm fq468-projection-registered-dot-uses-the-complete-ranked-model-operands
  (let* ((clock (+ k (* 2 n)))
         (source-prefix (nfix (- n (+ row 2))))
         (global-row (+ (* 16 tile-number) row)))
    (implies (and (natp k) (natp n) (natp tile-number) (< tile-number 4) (natp row) (< row 16)
                  (pe-empty (fq468-projection-tile-state tile k outs))
                  (fq468-projection-tile-window n k tile outs)
                  (fq468-projection-tile-parent-window n k tile-number tile parent outs)
                  (fq468-projection-row-cell-window n k row tile outs)
                  (fq468-projection-row-dot-read row tile clock outs)
                  (fq468-projection-row-admission-window n k row tile outs)
                  (fq468-projection-columns-have-rank 0 256 parent adapter engine k outs)
                  (fq468-projection-column-window n k parent adapter engine tile outs)
                  (fq468-projection-parent-operand-window source-prefix k parent xs stripes outs)
                  (equal (fq468-projection-column-rank source-prefix k parent outs) 256)
                  (equal (len xs) 256)
                  (equal (len stripes) 256)
                  (true-listp xs) (true-listp stripes)
                  (fq468-projection-a16-list-p xs))
             (equal (logext 35 (fq468-projection-tile-pin 'dot tile (+ 2 clock) outs))
                    (acl2::ssv-dot xs stripes global-row))))
  :hints (("Goal"
           :use ((:instance fq468-projection-delayed-row-admissions-are-the-parent-column-records
                            (columns 256))
                 (:instance fq468-projection-parent-records-are-the-ranked-model-prefix
                            (n (nfix (- n (+ row 2)))))
                 (:instance acl2::take-of-len-free (acl2::len 256) (acl2::x xs))
                 (:instance acl2::take-of-len-free (acl2::len 256) (acl2::x stripes))
                 (:instance fq468-projection-row-registered-dot-follows-the-admitted-columns
                            (tile tile-number) (tile-map tile) (parent-map parent)))
           :in-theory (disable fq468-projection-row-admitted-effects fq468-projection-column-effects
                               fq468-projection-column-window fq468-projection-parent-column-records
                               fq468-projection-parent-operand-window acl2::ssv-dot take
                               acl2::take-of-len-free fq468-projection-take-the-next-column)
           :do-not-induct t))
  :rule-classes nil)
