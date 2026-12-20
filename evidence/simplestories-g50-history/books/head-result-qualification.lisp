(in-package "SV")

(include-book "head-result-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-model-metadata" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; A received row counts as an acceptance while its comparison is pending.
; The selector's expected index advances on COMPARE, one clock later.
(defund fq468-head-accepted-rank (argmax k outs)
  (+ (fq468-head-scan-rank argmax k outs)
     (if (equal (fq468-projection-tile-pin 'phase argmax k outs) 4) 1 0)))

(defund fq468-head-result-rank-clock (argmax k outs)
  (let* ((next (+ k 2))
         (phase (fq468-projection-tile-pin 'phase argmax k outs))
         (rank (fq468-head-scan-rank argmax k outs))
         (compare (equal phase 4))
         (take (fq468-head-row-take argmax k outs)))
    (and (member-equal phase '(1 4))
         (< rank 4019)
         (implies compare (not take))
         (equal (fq468-projection-tile-pin 'phase argmax next outs)
                (cond ((and compare (equal rank 4018)) 2) (compare 1) (take 4) (t 1)))
         (equal (fq468-head-scan-rank argmax next outs) (+ rank (if compare 1 0))))))

(defun fq468-head-result-rank-window (n k argmax outs)
  (if (zp n)
      t
    (and (fq468-head-result-rank-window (1- n) k argmax outs)
         (fq468-head-result-rank-clock argmax (+ k (* 2 (1- n))) outs))))

(local
 (defthm fq468-head-acceptance-advances-accepted-rank-once
   (implies (fq468-head-result-rank-clock argmax k outs)
            (equal (fq468-head-accepted-rank argmax (+ k 2) outs)
                   (+ (fq468-head-accepted-rank argmax k outs)
                      (if (fq468-head-row-take argmax k outs) 1 0))))
   :hints (("Goal" :in-theory (e/d (fq468-head-accepted-rank fq468-head-result-rank-clock)
                                  (fq468-head-row-take))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-head-accepted-rank-counts-physical-transfers
  (implies (and (natp n) (natp k)
                (equal (fq468-head-accepted-rank argmax k outs) 0)
                (fq468-head-result-rank-window n k argmax outs))
           (equal (fq468-head-accepted-rank argmax (+ k (* 2 n)) outs)
                  (len (fq468-head-argmax-observed-rows n k argmax outs))))
  :hints (("Goal" :induct (fq468-head-result-rank-window n k argmax outs)
           :in-theory (disable fq468-head-accepted-rank fq468-head-result-rank-clock
                               fq468-head-row-take fq468-head-offered-row))
          ("Subgoal *1/2"
           :use ((:instance fq468-head-acceptance-advances-accepted-rank-once
                            (k (+ k (* 2 (1- n))))))))
  :rule-classes nil)

(local
 (defthm fq468-head-result-rank-window-includes-each-prefix
   (implies (and (natp i) (natp n) (<= i n)
                 (fq468-head-result-rank-window n k argmax outs))
            (fq468-head-result-rank-window i k argmax outs))
   :hints (("Goal" :induct (fq468-head-result-rank-window n k argmax outs))
           ("Subgoal *1/2" :cases ((equal i n))))
   :rule-classes nil))

(defthm fq468-head-accepted-row-is-indexed-by-the-prior-transfer-count
  (let ((rank (len (fq468-head-argmax-observed-rows i k argmax outs)))
        (all (fq468-head-argmax-observed-rows n k argmax outs))
        (clock (+ k (* 2 i))))
    (implies (and (natp i) (natp n) (< i n) (natp k)
                  (fq468-head-row-take argmax clock outs))
             (and (< rank (len all))
                  (equal (nth rank all) (fq468-head-offered-row argmax clock outs)))))
  :hints (("Goal" :use ((:instance fq468-head-argmax-observed-rows-split
                                   (left (+ 1 i)) (right (- n (+ 1 i)))))
           :expand ((fq468-head-argmax-observed-rows (+ 1 i) k argmax outs))
           :in-theory (disable fq468-head-offered-row fq468-head-row-take
                               fq468-head-argmax-observed-rows nth)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-head-each-argmax-admission-carries-its-qualified-model-logit
  (let* ((n (fq468-head-cut-clocks cuts))
         (clock (+ k (* 2 i)))
         (rank (fq468-head-scan-rank argmax clock outs))
         (row (fq468-head-offered-row argmax clock outs))
         (logits (fq468-head-model-logits xs input-exp image))
         (basis (fq468-head-model-basis input-exp)))
    (implies (and (natp k) (natp i) (< i n)
                  (equal (fq468-head-accepted-rank argmax k outs) 0)
                  (fq468-head-result-rank-window n k argmax outs)
                  (fq468-head-completed-group-cuts cuts 0 k xs input-exp image engine tiles wrapper outs)
                  (fq468-head-result-route-cuts cuts 0 k engine wrapper datapath shell argmax outs)
                  (fq468-head-row-take argmax clock outs)
                  (signed-byte-p 8 input-exp) (<= -101 input-exp)
                  (fq468-head-image-has-pinned-tied-regions image))
             (and (< rank 4019)
                  (equal row (nth rank logits))
                  (hc-in-order-row row rank basis)
                  (implies (equal rank 0)
                           (equal (logext 8 (hc-tuple-exp row)) basis)))))
  :hints (("Goal"
           :use (fq468-head-argmax-accepts-all-4019-model-logits-in-order
                 fq468-head-first-row-sets-the-reference-basis
                 (:instance fq468-head-accepted-row-is-indexed-by-the-prior-transfer-count
                            (n (fq468-head-cut-clocks cuts)))
                 (:instance fq468-head-result-rank-window-includes-each-prefix
                            (n (fq468-head-cut-clocks cuts)) (i (+ 1 i)))
                 (:instance fq468-head-accepted-rank-counts-physical-transfers (n i))
                 (:instance fq468-head-model-logit-is-in-order-at-every-vocabulary-index
                            (rank (fq468-head-scan-rank argmax (+ k (* 2 i)) outs))))
           :expand ((fq468-head-result-rank-window (+ 1 i) k argmax outs))
           :in-theory (e/d (fq468-head-accepted-rank fq468-head-result-rank-clock)
                            (fq468-head-scan-rank fq468-head-completed-group-cuts
                             fq468-head-result-route-cuts fq468-head-cut-clocks
                             fq468-head-result-rank-window fq468-head-argmax-observed-rows
                             fq468-head-row-take fq468-head-offered-row fq468-head-model-logits
                             fq468-head-model-basis hc-in-order-row nth logext))
           :do-not-induct t))
  :rule-classes nil)
