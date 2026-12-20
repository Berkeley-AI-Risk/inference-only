(in-package "SV")

(include-book "projection-native-normalizer-job-labels" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-group-successor" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(local (defthm fq468-normalizer-cursor-valid-bit-cases
  (implies (unsigned-byte-p 1 value)
           (or (equal value 0) (equal value 1)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))
  :rule-classes nil))

(local (defthm fq468-wrapper-cursor-is-the-parent-result-counter
  (equal (fq468-projection-tile-pin 'expected-row (fq468-g50-projection-native-wrapper-view) k outs)
         (fq468-group-retirement-pin 'row-seen k outs))
  :hints (("Goal" :in-theory (e/d (fq468-g50-projection-native-wrapper-view
                                   fq468-projection-tile-pin fq468-group-retirement-pin)
                                  (lhs-eval-zx nth))))
  :rule-classes nil))

(defthm fq468-g50-native-normalizer-takes-the-expected-job-row-and-terminal-bit
  (let* ((outs (fq468-outputs envs initst))
         (engine (fq468-g50-projection-native-postscale-view))
         (wrapper (fq468-g50-projection-native-wrapper-view))
         (normalizer (fq468-projection-native-normalizer-view))
         (cursor (fq468-group-retirement-pin 'row-seen k outs)))
    (implies (and (fq468-projection-native-normalizer-inputs k envs outs)
                  (fq468-projection-normalizer-takes-row normalizer k outs))
             (and (equal (fq468-projection-tile-pin 'input-row normalizer k outs) cursor)
                  (equal (fq468-projection-tile-pin 'input-last normalizer k outs)
                         (if (equal (+ 1 cursor) (fq468-projection-tile-pin 'rows wrapper k outs)) 1 0))
                  (equal (fq468-projection-tile-pin 'result-valid engine k outs) 1)
                  (equal (fq468-projection-tile-pin 'phase wrapper k outs) 3))))
  :hints (("Goal"
           :use (fq468-g50-native-ordinary-projection-transfers-the-same-row-to-the-normalizer
                 fq468-g50-native-wrapper-on-a-live-offer-uses-the-exact-row-guard
                 fq468-g50-native-wrapper-on-an-empty-offer-holds-valid-low-without-reading-stale-tags
                 (:instance fq468-wrapper-cursor-is-the-parent-result-counter
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-normalizer-cursor-valid-bit-cases
                   (value (fq468-projection-tile-pin 'result-valid
                            (fq468-g50-projection-native-postscale-view) k (fq468-outputs envs initst)))))
           :in-theory (union-theories (theory 'minimal-theory)
                        '(fq468-projection-native-normalizer-inputs fq468-projection-native-wrapper-inputs
                          fq468-projection-native-wrapper-matching-tag-p fq468-projection-wrapper-takes-result
                          integer-range-p unsigned-byte-p (:executable-counterpart expt)))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-projection-native-normalizer-total-window (n k total outs)
  (if (zp n)
      t
    (let ((clock (+ k (* 2 (1- n)))))
      (and (fq468-projection-native-normalizer-total-window (1- n) k total outs)
           (equal (fq468-projection-tile-pin 'rows (fq468-g50-projection-native-wrapper-view) clock outs)
                  total)))))

; The cursor determines the absolute job rank. The input records contribute
; the physical signed payload and exponent in their accepted order.
(defun fq468-projection-index-job-rows (records rank total)
  (if (endp records)
      nil
    (cons (list rank (cadar records) (caddar records) (if (equal (+ 1 rank) total) 1 0))
          (fq468-projection-index-job-rows (cdr records) (+ 1 rank) total))))

(local (defthm fq468-projection-index-job-rows-of-nil
  (equal (fq468-projection-index-job-rows nil rank total) nil)))

(defthm fq468-projection-index-job-rows-appends
  (implies (natp rank)
           (equal (fq468-projection-index-job-rows (append earlier later) rank total)
                  (append (fq468-projection-index-job-rows earlier rank total)
                          (fq468-projection-index-job-rows later (+ rank (len earlier)) total))))
  :hints (("Goal" :induct (fq468-projection-index-job-rows earlier rank total))))

(local (defthm fq468-normalizer-accepted-job-record-takes-its-index-from-the-cursor
  (let* ((outs (fq468-outputs envs initst))
         (engine (fq468-g50-projection-native-postscale-view))
         (wrapper (fq468-g50-projection-native-wrapper-view))
         (normalizer (fq468-projection-native-normalizer-view)))
    (implies (and (fq468-projection-native-normalizer-inputs k envs outs)
                  (fq468-projection-normalizer-takes-row normalizer k outs)
                  (equal (fq468-projection-tile-pin 'rows wrapper k outs) total))
             (equal (list (fq468-projection-normalizer-job-row normalizer k outs))
                    (fq468-projection-index-job-rows
                     (list (fq468-projection-normalizer-observed-row engine normalizer k outs))
                     (fq468-group-retirement-pin 'row-seen k outs) total))))
  :hints (("Goal"
           :use (fq468-g50-native-normalizer-takes-the-expected-job-row-and-terminal-bit)
           :in-theory (e/d (fq468-projection-normalizer-job-row fq468-projection-normalizer-observed-row)
                           (fq468-outputs fq468-group-retirement-pin fq468-projection-tile-pin
                            fq468-g50-projection-native-postscale-view fq468-g50-projection-native-wrapper-view
                            fq468-projection-native-normalizer-view fq468-projection-normalizer-takes-row
                            fq468-projection-native-normalizer-inputs logext))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-normalizer-job-indices-follow-the-accepted-result-cursor
  (let* ((outs (fq468-outputs envs initst))
         (engine (fq468-g50-projection-native-postscale-view))
         (normalizer (fq468-projection-native-normalizer-view))
         (start (fq468-group-retirement-pin 'row-seen k outs)))
    (implies (and (natp n) (natp k) (natp start)
                  (fq468-projection-native-normalizer-window n k envs outs)
                  (fq468-group-before-retirement-window n k envs outs)
                  (fq468-projection-native-normalizer-total-window n k total outs))
             (equal (fq468-projection-normalizer-job-rows n k normalizer outs)
                    (fq468-projection-index-job-rows
                     (fq468-projection-normalizer-observed-rows n k engine normalizer outs) start total))))
  :hints (("Goal"
           :induct (fq468-projection-native-normalizer-window n k envs (fq468-outputs envs initst))
           :in-theory (disable fq468-outputs fq468-group-retirement-pin fq468-group-runs-on-clock
                               fq468-group-done-ready fq468-projection-tile-pin
                               fq468-g50-projection-native-postscale-view fq468-g50-projection-native-wrapper-view
                               fq468-projection-native-normalizer-view fq468-projection-native-normalizer-inputs
                               fq468-projection-normalizer-takes-row fq468-projection-normalizer-job-row
                               fq468-projection-normalizer-observed-row fq468-projection-wrapper-observed-results
                               fq468-projection-index-job-rows)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-normalizer-accepted-job-record-takes-its-index-from-the-cursor
                   (k (+ k (* 2 (1- n)))))
                 (:instance fq468-g50-before-retirement-the-row-cursor-counts-accepted-wrapper-results
                   (n (1- n)))
                 (:instance fq468-g50-native-normalizer-receives-the-ordered-wrapper-history
                   (n (1- n))))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-projection-native-normalizer-gap-window (n k envs outs)
  (if (zp n)
      t
    (let* ((clock (+ k (* 2 (1- n))))
           (engine (fq468-g50-projection-native-postscale-view))
           (wrapper (fq468-g50-projection-native-wrapper-view)))
      (and (fq468-projection-native-normalizer-gap-window (1- n) k envs outs)
           (fq468-projection-native-normalizer-inputs clock envs outs)
           (or (not (equal (fq468-projection-tile-pin 'result-valid engine clock outs) 1))
               (not (equal (fq468-projection-tile-pin 'phase wrapper clock outs) 3)))))))

(defthm fq468-g50-native-normalizer-gap-has-no-accepted-job-rows
  (let* ((outs (fq468-outputs envs initst))
         (normalizer (fq468-projection-native-normalizer-view)))
    (implies (fq468-projection-native-normalizer-gap-window n k envs outs)
             (equal (fq468-projection-normalizer-job-rows n k normalizer outs) nil)))
  :hints (("Goal"
           :induct (fq468-projection-native-normalizer-gap-window n k envs (fq468-outputs envs initst))
           :in-theory (disable fq468-outputs fq468-projection-native-normalizer-inputs
                               fq468-projection-normalizer-takes-row fq468-projection-tile-pin
                               fq468-projection-native-normalizer-view fq468-g50-projection-native-wrapper-view
                               fq468-g50-projection-native-postscale-view))
          ("Subgoal *1/2"
           :use ((:instance fq468-g50-native-normalizer-takes-the-expected-job-row-and-terminal-bit
                   (k (+ k (* 2 (1- n))))))
           :do-not-induct t))
  :rule-classes nil)
