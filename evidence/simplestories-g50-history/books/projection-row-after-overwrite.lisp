(in-package "SV")

(include-book "projection-column-records" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(defund fq468-projection-row-overwrites (row map k outs)
  (and (fq468-projection-tile-write-enabled row map k outs)
       (equal (ftl-pf (fq468-projection-tile-state map k outs)) 1)))

(defun fq468-projection-row-overwritten-p (n k row map outs)
  (and (not (zp n))
       (or (fq468-projection-row-overwrites row map (+ k (* 2 (1- n))) outs)
           (fq468-projection-row-overwritten-p (1- n) k row map outs))))

; The cell may contain arbitrary four-valued data before the first overwrite.
; Starting on the overwrite clock, require the write or hold transition.
(defun fq468-projection-row-overwrite-window (n k row map outs)
  (or (zp n)
      (and (fq468-projection-row-overwrite-window (1- n) k row map outs)
           (implies (fq468-projection-row-overwritten-p n k row map outs)
                    (fq468-projection-row-cell-clock row map (+ k (* 2 (1- n))) outs)))))

(local (in-theory (disable fq468-projection-tile-pin fq468-projection-tile-state
                           fq468-projection-tile-write-enabled ftl-field-functions
                           ftl-pf ftl-pq logext loghead logtail)))

(local (defthm fq468-projection-known-row-stays-known-on-a-cell-clock
  (implies (and (fq468-projection-row-cell-clock row map k outs)
                (or (integerp (fq468-projection-row-cell row map k outs))
                    (fq468-projection-row-overwrites row map k outs)))
           (integerp (fq468-projection-row-cell row map (+ 2 k) outs)))
  :hints (("Goal" :in-theory (enable fq468-projection-row-overwrites
                                    fq468-projection-row-cell-clock)))
  :rule-classes nil))

(defthm fq468-projection-row-is-known-after-its-first-overwrite
  (implies (and (natp n) (natp k)
                (fq468-projection-row-overwrite-window n k row map outs)
                (fq468-projection-row-overwritten-p n k row map outs))
           (integerp (fq468-projection-row-cell row map (+ k (* 2 n)) outs)))
  :hints (("Goal" :induct (fq468-projection-row-overwrite-window n k row map outs))
          ("Subgoal *1/2" :use ((:instance fq468-projection-known-row-stays-known-on-a-cell-clock
                                           (k (+ k (* 2 (1- n))))))))
  :rule-classes nil)

(local (defun fq468-projection-effects-have-an-overwrite (effects)
  (and (consp effects)
       (or (caddar effects)
           (fq468-projection-effects-have-an-overwrite (cdr effects))))))

(local (defthm fq468-projection-row-effect-flags-the-overwrite
  (iff (caddr (fq468-projection-row-effect age k row tile-map parent-map outs))
       (fq468-projection-row-overwrites row tile-map (+ k (* 2 age)) outs))
  :hints (("Goal" :in-theory (enable fq468-projection-row-effect
                                    fq468-projection-row-overwrites)))))

(local (defthm fq468-projection-row-overwrite-is-in-its-effects
  (iff (fq468-projection-effects-have-an-overwrite
        (fq468-projection-row-effects n k row tile-map parent-map outs))
       (fq468-projection-row-overwritten-p n k row tile-map outs))
  :hints (("Goal" :induct (fq468-projection-row-effects n k row tile-map parent-map outs))
          ("Subgoal *1/3" :in-theory (enable fq468-projection-row-effect
                                             fq468-projection-row-overwrites)))))

(local (defun fq468-projection-check-w10-encodings (n)
  (or (zp n)
      (and (equal (acl2::ssv-signed (1- n) 10) (logext 10 (1- n)))
           (fq468-projection-check-w10-encodings (1- n))))))

(local (defthm fq468-projection-checked-w10-encoding-at-index
  (implies (and (natp n) (natp word) (< word n) (fq468-projection-check-w10-encodings n))
           (equal (acl2::ssv-signed word 10) (logext 10 word)))
  :hints (("Goal" :induct (fq468-projection-check-w10-encodings n)
           :in-theory (disable acl2::ssv-signed)))
  :rule-classes nil))

(local (assert-event (fq468-projection-check-w10-encodings 1024)))

(local (defthm fq468-projection-w10-encoding-is-a-logext
  (implies (unsigned-byte-p 10 word)
           (equal (acl2::ssv-signed word 10) (logext 10 word)))
  :hints (("Goal" :use ((:instance fq468-projection-checked-w10-encoding-at-index (n 1024)))
           :in-theory (e/d (unsigned-byte-p integer-range-p)
                           (acl2::ssv-signed fq468-projection-check-w10-encodings))))
  :rule-classes nil))

(local (defthm fq468-projection-w10-bits-are-loghead-logtail
  (implies (natp bit)
           (equal (acl2::ssv-bits stripe bit 10) (loghead 10 (logtail bit stripe))))
  :hints (("Goal" :in-theory (enable acl2::ssv-bits bitops::expt-2-is-ash logtail)))))

(local (defthm fq468-projection-reference-w10-is-the-tile-row
  (implies (and (natp tile) (natp row) (< row 16))
           (equal (logext 10 (ftl-weight-row row (loghead 160 (logtail (* 160 tile) stripe))))
                  (acl2::ssv-w10 stripe (+ (* 16 tile) row))))
  :hints (("Goal"
           :use ((:instance fq468-projection-w10-encoding-is-a-logext
                            (word (loghead 10 (logtail (* 10 (+ (* 16 tile) row)) stripe))))
                 (:instance bitops::unsigned-byte-p-of-loghead
                            (acl2::size 10) (acl2::size1 10)
                            (acl2::i (logtail (* 10 (+ (* 16 tile) row)) stripe))))
           :in-theory (e/d (acl2::ssv-w10 ftl-weight-row)
                            (acl2::ssv-signed acl2::ssv-bits bitops::unsigned-byte-p-of-loghead))))))

(local (defthm fq468-projection-w10-product-is-untruncated
  (implies (and (signed-byte-p 16 x) (natp global-row))
           (equal (ftl-mul (acl2::ssv-w10 stripe global-row) x)
                  (* x (acl2::ssv-w10 stripe global-row))))
  :hints (("Goal" :in-theory (enable ftl-mul acl2::logext-identity)
           :use ((:instance fq468-projection-product-fits-the-tile-register (row global-row)))))))

(local (defthm fq468-projection-overwrite-window-clock-applies-the-parent-operands
  (let* ((clock (+ k (* 2 age)))
         (effect (fq468-projection-row-effect age k row tile-map parent-map outs))
         (old (logext 35 (fq468-projection-row-cell row tile-map clock outs))))
    (implies (and (natp k) (natp age) (natp tile) (< tile 4)
                  (pe-empty (fq468-projection-tile-state tile-map k outs))
                  (fq468-projection-tile-window age k tile-map outs)
                  (fq468-projection-tile-parent-window age k tile tile-map parent-map outs)
                  (fq468-projection-row-cell-clock row tile-map clock outs))
             (equal (logext 35 (fq468-projection-row-cell row tile-map (+ 2 clock) outs))
                    (if effect
                        (fq468-projection-column-commit (car effect) (cadr effect) (+ (* 16 tile) row)
                                                       old (caddr effect))
                      old))))
  :hints (("Goal"
           :use ((:instance fq468-projection-tile-enabled-write-uses-an-earlier-parent-admission (n age)))
           :in-theory (e/d (fq468-projection-row-cell-clock fq468-projection-row-effect
                            fq468-projection-column-commit)
                           (ftl-mul ftl-weight-row acl2::ssv-w10))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-projection-column-overwrite-discards-the-previous-value
  (implies first
           (equal (fq468-projection-column-commit x stripe row previous first)
                  (logext 35 (* x (acl2::ssv-w10 stripe row)))))
  :hints (("Goal" :in-theory (enable fq468-projection-column-commit)))))

(defthm fq468-projection-row-folds-its-writes-after-the-first-overwrite
  (implies (and (natp n) (natp k) (natp tile) (< tile 4)
                (pe-empty (fq468-projection-tile-state tile-map k outs))
                (fq468-projection-tile-window n k tile-map outs)
                (fq468-projection-tile-parent-window n k tile tile-map parent-map outs)
                (fq468-projection-row-overwrite-window n k row tile-map outs)
                (fq468-projection-row-overwritten-p n k row tile-map outs))
           (equal (logext 35 (fq468-projection-row-cell row tile-map (+ k (* 2 n)) outs))
                  (fq468-projection-fold-row-effects
                   (fq468-projection-row-effects n k row tile-map parent-map outs)
                   (+ (* 16 tile) row) stale)))
  :hints (("Goal" :induct (fq468-projection-row-effects n k row tile-map parent-map outs)
           :in-theory (disable fq468-projection-column-commit))
          ("Subgoal *1/2"
           :use ((:instance fq468-projection-overwrite-window-clock-applies-the-parent-operands
                            (age (1- n)))))
          ("Subgoal *1/3"
           :use ((:instance fq468-projection-overwrite-window-clock-applies-the-parent-operands
                            (age (1- n))))
           :in-theory (enable fq468-projection-row-effect fq468-projection-row-overwrites)))
  :rule-classes nil)

(local (defthm fq468-projection-effects-overwrite-in-append
  (iff (fq468-projection-effects-have-an-overwrite (append later earlier))
       (or (fq468-projection-effects-have-an-overwrite later)
           (fq468-projection-effects-have-an-overwrite earlier)))
  :hints (("Goal" :induct (append later earlier)))))

(local (defthm fq468-projection-column-effects-have-the-first-overwrite
  (iff (fq468-projection-effects-have-an-overwrite (fq468-projection-column-effects xs stripes first))
       (and (consp xs) first))
  :hints (("Goal" :induct (fq468-projection-column-effects xs stripes first)))))

(local (defthm fq468-projection-fold-row-effects-respects-append
  (equal (fq468-projection-fold-row-effects (append later earlier) row stale)
         (fq468-projection-fold-row-effects
          later row (fq468-projection-fold-row-effects earlier row stale)))
  :hints (("Goal" :induct (append later earlier)))))

(local (defthm fq468-projection-fold-of-column-effects-is-commit-row
  (equal (fq468-projection-fold-row-effects (fq468-projection-column-effects xs stripes first) row stale)
         (fq468-projection-commit-row xs stripes row stale first))
  :hints (("Goal" :induct (fq468-projection-commit-row xs stripes row stale first)))))

(defthm fq468-projection-known-row-is-the-complete-model-fold
  (let ((global-row (+ (* 16 tile) row))
        (clock (+ k (* 2 n))))
    (implies (and (natp k) (natp n) (natp tile) (< tile 4) (natp row) (< row 16)
                  (pe-empty (fq468-projection-tile-state tile-map k outs))
                  (fq468-projection-tile-window n k tile-map outs)
                  (fq468-projection-tile-parent-window n k tile tile-map parent-map outs)
                  (fq468-projection-row-overwrite-window n k row tile-map outs)
                  (equal (fq468-projection-row-effects n k row tile-map parent-map outs)
                         (fq468-projection-column-effects xs stripes t))
                  (equal (len xs) 256) (equal (len stripes) 256)
                  (fq468-projection-a16-list-p xs))
             (and (integerp (fq468-projection-row-cell row tile-map clock outs))
                  (equal (logext 35 (fq468-projection-row-cell row tile-map clock outs))
                         (acl2::ssv-dot xs stripes global-row)))))
  :hints (("Goal"
           :use (fq468-projection-row-overwrite-is-in-its-effects
                 (:instance fq468-projection-column-effects-have-the-first-overwrite (first t))
                 (:instance fq468-projection-row-is-known-after-its-first-overwrite (map tile-map))
                 (:instance fq468-projection-row-folds-its-writes-after-the-first-overwrite (stale 0))
                 (:instance fq468-projection-first-to-last-commits-equal-the-model-dot
                            (row (+ (* 16 tile) row)) (stale 0)))
           :in-theory (disable fq468-projection-row-overwrite-window
                               fq468-projection-row-overwritten-p
                               fq468-projection-row-overwrite-is-in-its-effects
                               fq468-projection-column-effects-have-the-first-overwrite
                               fq468-projection-column-effects fq468-projection-row-effects
                               acl2::ssv-dot fq468-projection-commit-row)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-projection-known-row-uses-the-complete-ranked-model-operands
  (let* ((clock (+ k (* 2 n)))
         (source-prefix (nfix (- n (+ row 2))))
         (global-row (+ (* 16 tile-number) row)))
    (implies (and (natp k) (natp n) (natp tile-number) (< tile-number 4) (natp row) (< row 16)
                  (pe-empty (fq468-projection-tile-state tile k outs))
                  (fq468-projection-tile-window n k tile outs)
                  (fq468-projection-tile-parent-window n k tile-number tile parent outs)
                  (fq468-projection-row-overwrite-window n k row tile outs)
                  (fq468-projection-row-admission-window n k row tile outs)
                  (fq468-projection-columns-have-rank 0 256 parent adapter engine k outs)
                  (fq468-projection-column-window n k parent adapter engine tile outs)
                  (fq468-projection-parent-operand-window source-prefix k parent xs stripes outs)
                  (equal (fq468-projection-column-rank source-prefix k parent outs) 256)
                  (equal (len xs) 256) (equal (len stripes) 256)
                  (true-listp xs) (true-listp stripes)
                  (fq468-projection-a16-list-p xs))
             (and (integerp (fq468-projection-row-cell row tile clock outs))
                  (equal (logext 35 (fq468-projection-row-cell row tile clock outs))
                         (acl2::ssv-dot xs stripes global-row)))))
  :hints (("Goal"
           :use ((:instance fq468-projection-delayed-row-admissions-are-the-parent-column-records
                            (columns 256))
                 (:instance fq468-projection-parent-records-are-the-ranked-model-prefix
                            (n (nfix (- n (+ row 2)))))
                 (:instance acl2::take-of-len-free (acl2::len 256) (acl2::x xs))
                 (:instance acl2::take-of-len-free (acl2::len 256) (acl2::x stripes))
                 (:instance fq468-projection-known-row-is-the-complete-model-fold
                            (tile tile-number) (tile-map tile) (parent-map parent)))
           :in-theory (disable fq468-projection-row-admitted-effects fq468-projection-column-effects
                               fq468-projection-column-window fq468-projection-parent-column-records
                               fq468-projection-row-overwrite-window fq468-projection-parent-operand-window
                               acl2::ssv-dot take acl2::take-of-len-free)
           :do-not-induct t))
  :rule-classes nil)
