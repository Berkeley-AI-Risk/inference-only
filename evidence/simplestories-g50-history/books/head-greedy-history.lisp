(in-package "SV")

(include-book "head-greedy-reference" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-greedy-fold" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-tile-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-head-scan-rank (argmax k outs)
  (if (equal (fq468-projection-tile-pin 'phase argmax k outs) 2)
      4019
    (nfix (fq468-projection-tile-pin 'expected-row argmax k outs))))

(defund fq468-head-pending-row (argmax k outs)
  (list (fq468-projection-tile-pin 'pending-token argmax k outs)
        (fq468-projection-tile-pin 'pending-scaled argmax k outs)
        (fq468-projection-tile-pin 'pending-exp argmax k outs)))

(defund fq468-head-best-row (argmax k outs)
  (if (equal (fq468-projection-tile-pin 'best-valid argmax k outs) 1)
      (list (fq468-projection-tile-pin 'best-token argmax k outs)
            (fq468-projection-tile-pin 'best-scaled argmax k outs)
            (fq468-projection-tile-pin 'best-exp argmax k outs))
    nil))

(defund fq468-head-offered-row (argmax k outs)
  (list (fq468-projection-tile-pin 'row-index argmax k outs)
        (fq468-projection-tile-pin 'row-scaled argmax k outs)
        (fq468-projection-tile-pin 'row-exp argmax k outs)))

(defund fq468-head-row-take (argmax k outs)
  (and (equal (fq468-projection-tile-pin 'row-valid argmax k outs) 1)
       (equal (fq468-projection-tile-pin 'row-ready argmax k outs) 1)))

; A qualified ROWS clock captures one immutable head tuple into the
; pending registers. Only the following COMPARE clock updates the
; incumbent. The strict comparison contract is the signed delta mux.
(defund fq468-head-greedy-clock (logits basis argmax k outs)
  (let* ((next (+ 2 k))
         (phase (fq468-projection-tile-pin 'phase argmax k outs))
         (rank (fq468-head-scan-rank argmax k outs))
         (compare (equal phase 4))
         (take (fq468-head-row-take argmax k outs))
         (last (and compare (equal rank 4018)))
         (pending (fq468-head-pending-row argmax k outs))
         (old (fq468-head-best-row argmax k outs))
         (better (or (not old)
                     (hc-raw-greater (hc-tuple-score pending) (hc-tuple-exp pending)
                                     (hc-tuple-score old) (hc-tuple-exp old)))))
    (and (member-equal phase '(1 4))
         (equal (fq468-projection-tile-pin 'reset-n argmax k outs) 1)
         (equal (fq468-projection-tile-pin 'clear argmax k outs) 0)
         (equal (fq468-projection-tile-pin 'locked argmax k outs) 1)
         (equal (fq468-projection-tile-pin 'fault argmax k outs) 0)
         (equal (fq468-projection-tile-pin 'upstream-fault argmax k outs) 0)
         (< rank 4019)
         (equal (fq468-projection-tile-pin 'expected-row argmax k outs) rank)
         (equal (fq468-projection-tile-pin 'row-ready argmax k outs) (if compare 0 1))
         (implies (posp rank)
                  (equal (logext 8 (fq468-projection-tile-pin 'row-zero-exp argmax k outs)) basis))
         (implies take
                  (and (equal (fq468-head-offered-row argmax k outs) (nth rank logits))
                       (hc-in-order-row (fq468-head-offered-row argmax k outs) rank basis)
                       (equal (fq468-projection-tile-pin 'row-last argmax k outs)
                              (if (equal rank 4018) 1 0))
                       (implies (equal rank 0)
                                (equal (logext 8 (hc-tuple-exp (fq468-head-offered-row argmax k outs))) basis))
                       (equal (fq468-head-pending-row argmax next outs) (fq468-head-offered-row argmax k outs))))
         (implies (and compare (equal rank 0))
                  (equal (fq468-projection-tile-pin 'row-zero-exp argmax next outs) (hc-tuple-exp pending)))
         (implies compare
                  (equal (fq468-projection-tile-pin 'row-better argmax k outs) (if better 1 0)))
         (equal (fq468-head-best-row argmax next outs) (if (and compare better) pending old))
         (equal (fq468-projection-tile-pin 'phase argmax next outs)
                (cond (last 2) (compare 1) (take 4) (t 1)))
         (equal (fq468-projection-tile-pin 'expected-row argmax next outs)
                (cond (last 0) (compare (+ 1 rank)) (t rank))))))

(defun fq468-head-greedy-window (n k logits basis argmax outs)
  (if (zp n)
      t
    (and (fq468-head-greedy-clock logits basis argmax k outs)
         (fq468-head-greedy-window (1- n) (+ 2 k) logits basis argmax outs))))

(defund fq468-head-prefix-invariant (logits basis argmax k outs)
  (let* ((rank (fq468-head-scan-rank argmax k outs))
         (prefix (fq468-head-model-prefix rank logits)))
    (and (hc-reverse-prefix prefix rank basis)
         (equal (fq468-head-best-row argmax k outs) (hc-first-maximum prefix basis))
         (implies (equal (fq468-projection-tile-pin 'phase argmax k outs) 4)
                  (and (equal (fq468-head-pending-row argmax k outs) (nth rank logits))
                       (hc-in-order-row (fq468-head-pending-row argmax k outs) rank basis))))))

(local
 (defthm fq468-head-prefix-adds-exactly-the-current-row
   (implies (natp rank)
            (equal (fq468-head-model-prefix (+ 1 rank) logits)
                   (cons (nth rank logits) (fq468-head-model-prefix rank logits))))
   :hints (("Goal" :expand ((fq468-head-model-prefix (+ 1 rank) logits))
            :in-theory (disable fq468-head-model-prefix nth)))
   :rule-classes nil))

(local
 (defthm fq468-head-prefix-add-preserves-qualification
   (implies (and (natp rank) (< rank 4019)
                 (hc-reverse-prefix (fq468-head-model-prefix rank logits) rank basis)
                 (hc-in-order-row (nth rank logits) rank basis))
            (hc-reverse-prefix (fq468-head-model-prefix (+ 1 rank) logits) (+ 1 rank) basis))
   :hints (("Goal" :use fq468-head-prefix-adds-exactly-the-current-row
            :in-theory (disable hc-in-order-row fq468-head-model-prefix nth)))
   :rule-classes nil))

(local
 (defthm fq468-head-owned-compare-extends-the-greedy-prefix
   (implies (and (integerp basis) (equal (fq468-projection-tile-pin 'phase argmax k outs) 4)
                 (fq468-head-greedy-clock logits basis argmax k outs)
                 (fq468-head-prefix-invariant logits basis argmax k outs))
            (fq468-head-prefix-invariant logits basis argmax (+ 2 k) outs))
   :hints (("Goal"
            :use ((:instance fq468-head-prefix-adds-exactly-the-current-row
                             (rank (fq468-head-scan-rank argmax k outs)))
                  (:instance fq468-head-prefix-add-preserves-qualification
                             (rank (fq468-head-scan-rank argmax k outs)))
                  (:instance hc-first-maximum-compares-with-the-actual-strict-order
                             (candidate (fq468-head-pending-row argmax k outs))
                             (previous (fq468-head-model-prefix (fq468-head-scan-rank argmax k outs) logits))
                             (index (+ 1 (fq468-head-scan-rank argmax k outs)))))
            :in-theory (e/d (fq468-head-greedy-clock fq468-head-prefix-invariant fq468-head-scan-rank
                             fq468-head-row-take)
                            (hc-first-maximum hc-raw-greater hc-in-order-row hc-reverse-prefix fq468-head-best-row
                             fq468-head-pending-row fq468-head-model-prefix nth))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-head-arrival-keeps-the-previous-incumbent
   (implies (and (not (equal (fq468-projection-tile-pin 'phase argmax k outs) 4))
                 (fq468-head-greedy-clock logits basis argmax k outs)
                 (fq468-head-prefix-invariant logits basis argmax k outs))
            (fq468-head-prefix-invariant logits basis argmax (+ 2 k) outs))
   :hints (("Goal"
            :in-theory (e/d (fq468-head-greedy-clock fq468-head-prefix-invariant fq468-head-scan-rank)
                            (hc-first-maximum hc-raw-greater hc-in-order-row fq468-head-best-row
                             fq468-head-pending-row fq468-head-model-prefix nth))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-head-greedy-prefix-invariant-holds-through-stalls-and-compares
  (implies (and (natp n) (natp k) (integerp basis)
                (fq468-head-prefix-invariant logits basis argmax k outs)
                (fq468-head-greedy-window n k logits basis argmax outs))
           (fq468-head-prefix-invariant logits basis argmax (+ k (* 2 n)) outs))
  :hints (("Goal"
           :induct (fq468-head-greedy-window n k logits basis argmax outs)
           :in-theory (disable fq468-head-greedy-clock fq468-head-prefix-invariant))
          ("Subgoal *1/2" :use (fq468-head-owned-compare-extends-the-greedy-prefix
                                fq468-head-arrival-keeps-the-previous-incumbent)))
  :rule-classes nil)

(defthm fq468-head-complete-scan-keeps-the-smallest-indexed-maximum
  (let* ((end (+ k (* 2 n)))
         (rows (fq468-head-model-prefix 4019 logits))
         (best (fq468-head-best-row argmax end outs)))
    (implies (and (natp n) (natp k) (integerp basis)
                  (equal (fq468-projection-tile-pin 'phase argmax k outs) 1)
                  (equal (fq468-projection-tile-pin 'expected-row argmax k outs) 0)
                  (not (fq468-head-best-row argmax k outs))
                  (equal (fq468-projection-tile-pin 'phase argmax end outs) 2)
                  (fq468-head-greedy-window n k logits basis argmax outs))
             (and (equal best (hc-first-maximum rows basis))
                  (implies (member-equal candidate rows)
                           (and (<= (hc-tuple-score-in-basis candidate basis)
                                    (hc-tuple-score-in-basis best basis))
                                (implies (equal (hc-tuple-score-in-basis candidate basis)
                                                (hc-tuple-score-in-basis best basis))
                                         (<= (hc-tuple-id best) (hc-tuple-id candidate))))))))
  :hints (("Goal" :use (fq468-head-greedy-prefix-invariant-holds-through-stalls-and-compares
                       (:instance hc-first-maximum-is-greatest-with-smallest-index-on-ties
                                  (rows (fq468-head-model-prefix 4019 logits)) (count 4019) (row candidate)))
           :expand ((fq468-head-model-prefix 0 logits) (hc-first-maximum nil basis)
                    (hc-reverse-prefix nil 0 basis))
           :in-theory (e/d (fq468-head-prefix-invariant fq468-head-scan-rank)
                           (fq468-head-greedy-window fq468-head-model-prefix hc-first-maximum
                            hc-reverse-prefix fq468-head-best-row))
           :do-not-induct t))
  :rule-classes nil)
