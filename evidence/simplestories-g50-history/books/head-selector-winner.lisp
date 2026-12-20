(in-package "SV")

(include-book "head-greedy-reference" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-selector-transcript" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-head-model-selector-scan (n k xs input-exp image argmax outs)
  (and (natp n) (natp k)
       (equal (fq468-projection-tile-pin 'phase argmax k outs) 1)
       (equal (fq468-projection-tile-pin 'expected-row argmax k outs) 0)
       (not (fq468-head-best-row argmax k outs))
       (fq468-head-selector-window n k argmax outs)
       (equal (fq468-head-argmax-observed-rows n k argmax outs)
              (fq468-head-model-logits xs input-exp image))
       (signed-byte-p 8 input-exp) (<= -101 input-exp)
       (fq468-head-image-has-pinned-tied-regions image)))

(defthm fq468-head-model-scan-establishes-greedy-window-and-final-cursor
  (let ((end (+ k (* 2 n)))
        (logits (fq468-head-model-logits xs input-exp image))
        (basis (fq468-head-model-basis input-exp)))
    (implies (fq468-head-model-selector-scan n k xs input-exp image argmax outs)
             (and (fq468-head-greedy-window n k logits basis argmax outs)
                  (fq468-head-selector-cursor 4019 basis argmax end outs))))
  :hints (("Goal"
           :use ((:instance fq468-head-model-transcript-establishes-the-ordered-greedy-scan (i n))
                 fq468-head-model-has-exactly-4019-rows)
           :in-theory (e/d (fq468-head-model-selector-scan)
                            (fq468-head-model-logits fq468-head-model-basis fq468-head-selector-window
                             fq468-head-greedy-window fq468-head-selector-cursor
                             fq468-head-argmax-observed-rows))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-head-fully-received-scan-is-at-final-compare-or-winner
  (let* ((end (+ k (* 2 n)))
         (phase (fq468-projection-tile-pin 'phase argmax end outs)))
    (implies (fq468-head-model-selector-scan n k xs input-exp image argmax outs)
             (or (equal phase 2)
                 (and (equal phase 4)
                      (equal (fq468-projection-tile-pin 'expected-row argmax end outs) 4018)))))
  :hints (("Goal"
           :use fq468-head-model-scan-establishes-greedy-window-and-final-cursor
           :in-theory (e/d (fq468-head-selector-cursor fq468-head-accepted-rank fq468-head-scan-rank)
                            (fq468-head-model-basis fq468-head-model-selector-scan
                             fq468-head-greedy-window logext))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-head-retired-model-scan-keeps-the-exact-greedy-winner
  (let* ((end (+ k (* 2 n)))
         (logits (fq468-head-model-logits xs input-exp image))
         (basis (fq468-head-model-basis input-exp))
         (winner (fq468-head-model-winner xs input-exp image)))
    (implies (and (fq468-head-model-selector-scan n k xs input-exp image argmax outs)
                  (not (equal (fq468-projection-tile-pin 'phase argmax end outs) 4)))
             (and (equal (fq468-projection-tile-pin 'phase argmax end outs) 2)
                  (equal (fq468-head-best-row argmax end outs) winner)
                  (implies (member-equal candidate (fq468-head-model-prefix 4019 logits))
                           (and (<= (hc-tuple-score-in-basis candidate basis)
                                    (hc-tuple-score-in-basis winner basis))
                                (implies (equal (hc-tuple-score-in-basis candidate basis)
                                                (hc-tuple-score-in-basis winner basis))
                                         (<= (hc-tuple-id winner) (hc-tuple-id candidate))))))))
  :hints (("Goal"
           :use (fq468-head-model-scan-establishes-greedy-window-and-final-cursor
                 fq468-head-fully-received-scan-is-at-final-compare-or-winner
                 (:instance fq468-head-complete-scan-keeps-the-smallest-indexed-maximum
                            (logits (fq468-head-model-logits xs input-exp image))
                            (basis (fq468-head-model-basis input-exp))))
           :in-theory (e/d (fq468-head-model-selector-scan fq468-head-model-winner fq468-head-model-basis)
                            (fq468-head-model-logits fq468-head-model-prefix fq468-head-best-row
                             fq468-head-greedy-window fq468-head-selector-cursor
                             fq468-head-selector-window fq468-head-argmax-observed-rows
                             hc-first-maximum hc-tuple-score-in-basis))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-head-one-final-compare-finishes-the-received-model-scan
  (let ((end (+ k (* 2 n))))
    (implies (and (fq468-head-model-selector-scan n k xs input-exp image argmax outs)
                  (equal (fq468-projection-tile-pin 'phase argmax end outs) 4)
                  (fq468-head-selector-clock argmax end outs))
             (and (fq468-head-model-selector-scan (+ 1 n) k xs input-exp image argmax outs)
                  (equal (fq468-projection-tile-pin 'phase argmax (+ 2 end) outs) 2))))
  :hints (("Goal" :use fq468-head-fully-received-scan-is-at-final-compare-or-winner
           :expand ((fq468-head-selector-window (+ 1 n) k argmax outs)
                    (fq468-head-argmax-observed-rows (+ 1 n) k argmax outs))
           :in-theory (e/d (fq468-head-model-selector-scan fq468-head-selector-clock
                            fq468-head-selector-compare-clock fq468-head-row-take)
                           (fq468-head-model-logits fq468-head-selector-window
                            fq468-head-argmax-observed-rows fq468-head-pending-row
                            fq468-head-best-row hc-raw-greater))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq468-head-model-reversed-prefix-is-qualified
   (implies (and (natp rank) (<= rank 4019) (signed-byte-p 8 input-exp) (<= -101 input-exp)
                 (fq468-head-image-has-pinned-tied-regions image))
            (hc-reverse-prefix (fq468-head-model-prefix rank (fq468-head-model-logits xs input-exp image))
                               rank (fq468-head-model-basis input-exp)))
   :hints (("Goal"
            :induct (fq468-head-model-prefix rank (fq468-head-model-logits xs input-exp image))
            :in-theory (disable fq468-head-model-logits fq468-head-model-basis hc-in-order-row nth)
            :do-not '(generalize eliminate-destructors))
           ("Subgoal *1/2"
            :use ((:instance fq468-head-model-logit-is-in-order-at-every-vocabulary-index
                             (rank (1- rank))))))
   :rule-classes nil))

(defthm fq468-head-retired-model-scan-has-a-present-in-range-winner
  (let* ((end (+ k (* 2 n)))
         (logits (fq468-head-model-logits xs input-exp image))
         (rows (fq468-head-model-prefix 4019 logits))
         (winner (fq468-head-model-winner xs input-exp image)))
    (implies (and (fq468-head-model-selector-scan n k xs input-exp image argmax outs)
                  (equal (fq468-projection-tile-pin 'phase argmax end outs) 2))
             (and (member-equal winner rows)
                  (natp (hc-tuple-id winner))
                  (< (hc-tuple-id winner) 4019)
                  (equal (fq468-projection-tile-pin 'best-valid argmax end outs) 1)
                  (equal (fq468-projection-tile-pin 'best-token argmax end outs)
                         (hc-tuple-id winner)))))
  :hints (("Goal"
           :use ((:instance fq468-head-retired-model-scan-keeps-the-exact-greedy-winner (candidate nil))
                 (:instance fq468-head-model-reversed-prefix-is-qualified (rank 4019))
                 (:instance hc-folded-incumbent-is-present-for-a-nonempty-scan
                            (rows (fq468-head-model-prefix 4019 (fq468-head-model-logits xs input-exp image)))
                            (basis (fq468-head-model-basis input-exp)) (count 4019))
                 (:instance hc-maximum-is-an-actual-input
                            (rows (fq468-head-model-prefix 4019 (fq468-head-model-logits xs input-exp image)))
                            (basis (fq468-head-model-basis input-exp)) (index 4019))
                 (:instance hc-row-in-a-prefix-has-a-smaller-id
                            (rows (fq468-head-model-prefix 4019 (fq468-head-model-logits xs input-exp image)))
                            (basis (fq468-head-model-basis input-exp)) (index 4019)
                            (candidate (fq468-head-model-winner xs input-exp image))))
           :expand ((fq468-head-model-prefix 4019 (fq468-head-model-logits xs input-exp image)))
           :in-theory (e/d (fq468-head-model-selector-scan fq468-head-model-winner fq468-head-best-row)
                           (fq468-head-model-logits fq468-head-model-prefix hc-first-maximum
                            hc-reverse-prefix member-equal hc-exponent-qualifies
                            fq468-head-greedy-window fq468-head-selector-window
                            fq468-head-argmax-observed-rows fq468-head-selector-cursor nth))
           :do-not-induct t))
  :rule-classes nil)
