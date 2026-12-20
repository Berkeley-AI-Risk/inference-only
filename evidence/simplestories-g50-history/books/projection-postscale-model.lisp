(in-package "SV")

(include-book "projection-postscale-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-projection-scale-model-input (record xs stripes meta input-exp)
  (let* ((row (car record))
         (exponent (+ input-exp (acl2::ssv-meta-exponent meta row) -15)))
    (and (natp row) (< row 64)
         (equal (cadr record) (acl2::ssv-dot xs stripes row))
         (equal (caddr record) (acl2::ssv-meta-multiplier meta row))
         (equal (cadddr record) exponent)
         (signed-byte-p 8 exponent))))

(defun fq468-projection-scale-model-window (n k engine tiles xs stripes meta input-exp outs)
  (if (zp n)
      t
    (let* ((clock (+ k (* 2 (1- n))))
           (record (fq468-projection-scale-issued-data engine tiles clock outs)))
      (and (fq468-projection-scale-model-window (1- n) k engine tiles xs stripes meta input-exp outs)
           (implies (and (fq468-projection-scale-advance engine clock outs)
                         (not (fq468-projection-scale-flush engine clock outs)) record)
                    (fq468-projection-scale-model-input record xs stripes meta input-exp))))))

(local (defthm fq468-projection-scale-model-window-covers-an-issue
  (let ((clock (+ k (* 2 age))))
    (implies (and (natp n) (natp age) (< age n)
                  (fq468-projection-scale-model-window n k engine tiles xs stripes meta input-exp outs)
                  (fq468-projection-scale-advance engine clock outs)
                  (not (fq468-projection-scale-flush engine clock outs))
                  (fq468-projection-scale-issued-data engine tiles clock outs))
             (fq468-projection-scale-model-input
              (fq468-projection-scale-issued-data engine tiles clock outs) xs stripes meta input-exp)))
  :hints (("Goal" :induct (fq468-projection-scale-model-window n k engine tiles xs stripes meta input-exp outs)
           :expand ((fq468-projection-scale-model-window n k engine tiles xs stripes meta input-exp outs))))
  :rule-classes nil))

(local (defthm fq468-projection-issued-model-record-scales-to-the-reference-row
  (let ((row (car record)))
    (implies (and (fq468-projection-scale-model-input record xs stripes meta input-exp)
                  (equal (len xs) 256) (fq468-projection-a16-list-p xs))
             (and (equal (fq468-projection-postscale (cadr record) (caddr record))
                         (nth row (acl2::ssv-group-values xs stripes meta 0)))
                  (equal (cadddr record) (nth row (acl2::ssv-group-exponents input-exp meta 0))))))
  :hints (("Goal"
           :use ((:instance fq468-projection-full-row-commits-and-scale-supply-the-model-raw-record
                            (row (car record)) (stale 0))
                 (:instance fq468-projection-first-to-last-commits-equal-the-model-dot
                            (row (car record)) (stale 0)))
           :in-theory (e/d (fq468-projection-scale-model-input acl2::logext-identity
                            unsigned-byte-p acl2::integer-range-p)
                           (fq468-projection-commit-row fq468-projection-postscale logext
                            acl2::ssv-dot acl2::ssv-meta-multiplier acl2::ssv-meta-exponent
                            acl2::ssv-group-values acl2::ssv-group-exponents nth))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-projection-offered-raw-row-and-exponent-match-the-model
  (let* ((clock (+ k (* 2 n)))
         (token (nth 3 (fq468-projection-scale-history n k engine tiles outs)))
         (row (cadr token)))
    (implies (and (natp k) (natp n)
                  (equal (fq468-projection-scale-captured-stages engine tiles k outs) '(nil nil nil nil))
                  (fq468-projection-scale-window n k engine tiles outs)
                  (fq468-projection-scale-model-window n k engine tiles xs stripes meta input-exp outs)
                  (equal (len xs) 256) (fq468-projection-a16-list-p xs)
                  (fq468-projection-scale-output-clock engine clock outs)
                  (equal (fq468-projection-tile-pin 'result-valid engine clock outs) 1))
             (and (equal (fq468-projection-tile-pin 'result-row engine clock outs)
                         (+ (fq468-projection-tile-pin 'row-base engine clock outs) row))
                  (equal (logext 50 (fq468-projection-tile-pin 'result-raw engine clock outs))
                         (nth row (acl2::ssv-group-values xs stripes meta 0)))
                  (equal (logext 8 (fq468-projection-tile-pin 'result-exponent engine clock outs))
                         (nth row (acl2::ssv-group-exponents input-exp meta 0))))))
  :hints (("Goal"
           :use (fq468-projection-offered-postscale-result-is-from-its-original-issue
                 (:instance fq468-projection-scale-model-window-covers-an-issue
                            (age (car (nth 3 (fq468-projection-scale-history n k engine tiles outs)))))
                 (:instance fq468-projection-issued-model-record-scales-to-the-reference-row
                            (record (cdr (nth 3 (fq468-projection-scale-history n k engine tiles outs))))))
           :in-theory (e/d (fq468-projection-scale-token-origin)
                           (fq468-projection-scale-window fq468-projection-scale-history
                            fq468-projection-scale-model-window logext nth))
           :do-not '(generalize eliminate-destructors)
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-projection-scale-row-selects-its-tile
  (implies (and (natp row) (< row 16) (natp tile-number))
           (equal (logtail 4 (+ row (* 16 tile-number))) tile-number))
  :hints (("Goal"
           :use ((:instance bitops::logtail-of-logapp-2
                            (acl2::n 4) (acl2::size 4) (acl2::i row) (acl2::j tile-number)))
           :in-theory (e/d (logapp acl2::loghead-identity unsigned-byte-p integer-range-p)
                           (bitops::logtail-of-logapp-2 logtail loghead))
           :do-not-induct t))))

(defthm fq468-projection-complete-ranked-dot-and-retained-metadata-supply-a-scale-issue
  (let* ((clock (+ k (* 2 n)))
         (next (+ 2 clock))
         (issued-row (+ (* 16 tile-number) row))
         (source-prefix (nfix (- n (+ row 2))))
         (tile (nth tile-number tiles)))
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
                  (equal (len xs) 256) (equal (len stripes) 256)
                  (true-listp xs) (true-listp stripes) (fq468-projection-a16-list-p xs)
                  (equal (fq468-projection-tile-pin 'issue engine clock outs) 1)
                  (equal (fq468-projection-tile-pin 'issue-row engine clock outs) issued-row)
                  (equal (fq468-projection-tile-pin 'multiplier tile next outs)
                         (acl2::ssv-meta-multiplier meta issued-row))
                  (equal (logext 8 (fq468-projection-tile-pin 'exponent tile next outs))
                         (+ input-exp (acl2::ssv-meta-exponent meta issued-row) -15))
                  (signed-byte-p 8 (+ input-exp (acl2::ssv-meta-exponent meta issued-row) -15)))
             (fq468-projection-scale-model-input
              (fq468-projection-scale-issued-data engine tiles clock outs) xs stripes meta input-exp)))
  :hints (("Goal"
           :use ((:instance fq468-projection-registered-dot-uses-the-complete-ranked-model-operands
                            (tile (nth tile-number tiles))))
           :in-theory (e/d (fq468-projection-scale-model-input fq468-projection-scale-issued-data
                            fq468-projection-scale-tile-data acl2::loghead-identity unsigned-byte-p
                            acl2::integer-range-p)
                           (fq468-projection-tile-window fq468-projection-tile-parent-window
                            fq468-projection-row-cell-window fq468-projection-row-admission-window
                            fq468-projection-column-window fq468-projection-parent-operand-window
                            fq468-projection-column-rank acl2::ssv-dot acl2::ssv-meta-multiplier
                            acl2::ssv-meta-exponent logext loghead logtail nth))
           :do-not '(generalize eliminate-destructors)
           :do-not-induct t))
  :rule-classes nil)
