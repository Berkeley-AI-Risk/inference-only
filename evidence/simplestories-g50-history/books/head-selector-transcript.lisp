(in-package "SV")

(include-book "head-result-qualification" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "ihs/logops-lemmas" :dir :system))

(defund fq468-head-selector-legal-offer (argmax k outs)
  (let ((row (fq468-projection-tile-pin 'expected-row argmax k outs)))
    (and (equal (fq468-projection-tile-pin 'row-index argmax k outs) row)
         (equal (fq468-projection-tile-pin 'row-last argmax k outs) (if (equal row 4018) 1 0))
         (or (equal row 0)
             (hc-exponent-qualifies (fq468-projection-tile-pin 'row-exp argmax k outs)
                                    (logext 8 (fq468-projection-tile-pin 'row-zero-exp argmax k outs)))))))

(defund fq468-head-selector-rows-clock (argmax k outs)
  (let* ((next (+ 2 k))
         (take (fq468-head-row-take argmax k outs))
         (row (fq468-head-offered-row argmax k outs)))
    (and (equal (fq468-projection-tile-pin 'row-ready argmax k outs) 1)
         (equal (fq468-projection-tile-pin 'phase argmax next outs)
                (cond ((not take) 1)
                      ((fq468-head-selector-legal-offer argmax k outs) 4)
                      (t 3)))
         (equal (fq468-projection-tile-pin 'expected-row argmax next outs)
                (fq468-projection-tile-pin 'expected-row argmax k outs))
         (equal (fq468-head-best-row argmax next outs) (fq468-head-best-row argmax k outs))
         (equal (fq468-projection-tile-pin 'row-zero-exp argmax next outs)
                (fq468-projection-tile-pin 'row-zero-exp argmax k outs))
         (implies take
                  (equal (fq468-head-pending-row argmax next outs)
                         (list (loghead 12 (hc-tuple-id row))
                               (hc-tuple-score row) (hc-tuple-exp row)))))))

(defund fq468-head-selector-compare-clock (argmax k outs)
  (let* ((next (+ 2 k))
         (rank (fq468-projection-tile-pin 'expected-row argmax k outs))
         (pending (fq468-head-pending-row argmax k outs))
         (best (fq468-head-best-row argmax k outs))
         (better (or (not best)
                     (hc-raw-greater (hc-tuple-score pending) (hc-tuple-exp pending)
                                     (hc-tuple-score best) (hc-tuple-exp best)))))
    (and (equal (fq468-projection-tile-pin 'row-ready argmax k outs) 0)
         (equal (fq468-projection-tile-pin 'row-better argmax k outs) (if better 1 0))
         (implies (and (natp rank) (< rank 4019))
                  (and (equal (fq468-projection-tile-pin 'phase argmax next outs)
                              (if (equal rank 4018) 2 1))
                       (equal (fq468-projection-tile-pin 'expected-row argmax next outs)
                              (if (equal rank 4018) 0 (+ 1 rank)))
                       (equal (fq468-projection-tile-pin 'row-zero-exp argmax next outs)
                              (if (equal rank 0) (hc-tuple-exp pending)
                                (fq468-projection-tile-pin 'row-zero-exp argmax k outs)))
                       (equal (fq468-head-best-row argmax next outs) (if better pending best)))))))

; The transition equations are independent of the model transcript.
; A malformed offer can fault the physical selector in ROWS.
(defund fq468-head-selector-clock (argmax k outs)
  (let ((phase (fq468-projection-tile-pin 'phase argmax k outs)))
    (and (member-equal phase '(1 4))
         (equal (fq468-projection-tile-pin 'reset-n argmax k outs) 1)
         (equal (fq468-projection-tile-pin 'clear argmax k outs) 0)
         (equal (fq468-projection-tile-pin 'locked argmax k outs) 1)
         (equal (fq468-projection-tile-pin 'fault argmax k outs) 0)
         (equal (fq468-projection-tile-pin 'upstream-fault argmax k outs) 0)
         (if (equal phase 1)
             (fq468-head-selector-rows-clock argmax k outs)
           (fq468-head-selector-compare-clock argmax k outs))
         (implies (fq468-head-row-take argmax k outs)
                  (equal (fq468-projection-tile-pin 'row-last argmax k outs)
                         (if (equal (fq468-projection-tile-pin 'row-index argmax k outs) 4018) 1 0))))))

(defun fq468-head-selector-window (n k argmax outs)
  (if (zp n)
      t
    (and (fq468-head-selector-window (1- n) k argmax outs)
         (fq468-head-selector-clock argmax (+ k (* 2 (1- n))) outs))))

(defund fq468-head-selector-cursor (accepted basis argmax k outs)
  (let ((phase (fq468-projection-tile-pin 'phase argmax k outs))
        (rank (fq468-head-scan-rank argmax k outs))
        (expected (fq468-projection-tile-pin 'expected-row argmax k outs)))
    (and (member-equal phase '(1 4 2))
         (natp expected)
         (if (equal phase 2) (equal expected 0) (< expected 4019))
         (equal accepted (fq468-head-accepted-rank argmax k outs))
         (implies (posp rank)
                  (equal (logext 8 (fq468-projection-tile-pin 'row-zero-exp argmax k outs)) basis))
         (implies (and (equal phase 4) (equal rank 0))
                  (equal (logext 8 (hc-tuple-exp (fq468-head-pending-row argmax k outs))) basis)))))

(local
 (defthm fq468-head-qualified-transcript-captures-the-next-legal-row
   (let* ((phase (fq468-projection-tile-pin 'phase argmax k outs))
          (take (fq468-head-row-take argmax k outs))
          (row (fq468-head-offered-row argmax k outs)))
     (implies (and (equal phase 1) take
                   (fq468-head-selector-clock argmax k outs)
                   (fq468-head-selector-cursor accepted basis argmax k outs)
                   (hc-in-order-row row accepted basis))
              (and (fq468-head-selector-legal-offer argmax k outs)
                   (equal (fq468-projection-tile-pin 'row-index argmax k outs) accepted)
                   (equal (fq468-head-pending-row argmax (+ 2 k) outs) row))))
   :hints (("Goal"
            :in-theory (e/d (fq468-head-selector-clock fq468-head-selector-rows-clock
                             fq468-head-selector-cursor fq468-head-selector-legal-offer
                             fq468-head-accepted-rank fq468-head-scan-rank
                             fq468-head-offered-row hc-in-order-row acl2::loghead-identity
                             unsigned-byte-p integer-range-p)
                            (logext loghead hc-exponent-qualifies))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-head-selector-step-follows-the-qualified-transcript
  (let ((take (fq468-head-row-take argmax k outs))
        (row (fq468-head-offered-row argmax k outs)))
    (implies (and (fq468-head-selector-clock argmax k outs)
                  (fq468-head-selector-cursor accepted basis argmax k outs)
                  (implies take (and (equal row (nth accepted logits))
                                     (hc-in-order-row row accepted basis)
                                     (implies (equal accepted 0)
                                              (equal (logext 8 (hc-tuple-exp row)) basis)))))
             (and (fq468-head-greedy-clock logits basis argmax k outs)
                  (fq468-head-selector-cursor (+ accepted (if take 1 0))
                                               basis argmax (+ 2 k) outs))))
  :hints (("Goal" :use fq468-head-qualified-transcript-captures-the-next-legal-row
           :cases ((equal (fq468-projection-tile-pin 'phase argmax k outs) 1)
                   (fq468-head-row-take argmax k outs)
                   (equal (fq468-projection-tile-pin 'expected-row argmax k outs) 0)
                   (equal (fq468-projection-tile-pin 'expected-row argmax k outs) 4018))
           :in-theory (e/d (fq468-head-selector-clock fq468-head-selector-rows-clock
                            fq468-head-selector-compare-clock fq468-head-selector-cursor
                            fq468-head-accepted-rank fq468-head-scan-rank fq468-head-greedy-clock
                            fq468-head-row-take)
                           ((tau-system) fq468-head-offered-row hc-in-order-row
                            fq468-head-selector-legal-offer fq468-head-pending-row fq468-head-best-row
                            hc-raw-greater hc-exponent-qualifies logext loghead nth))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq468-head-selector-transcript-qualifies-every-accepted-score
   (let* ((clock (+ k (* 2 i)))
          (accepted (len (fq468-head-argmax-observed-rows i k argmax outs)))
          (row (fq468-head-offered-row argmax clock outs))
          (logits (fq468-head-model-logits xs input-exp image))
          (basis (fq468-head-model-basis input-exp)))
     (implies (and (natp i) (natp n) (< i n) (natp k)
                   (equal (fq468-head-argmax-observed-rows n k argmax outs) logits)
                   (fq468-head-row-take argmax clock outs)
                   (signed-byte-p 8 input-exp) (<= -101 input-exp)
                   (fq468-head-image-has-pinned-tied-regions image))
              (and (equal row (nth accepted logits))
                   (hc-in-order-row row accepted basis)
                   (implies (equal accepted 0)
                            (equal (logext 8 (hc-tuple-exp row)) basis)))))
   :hints (("Goal"
            :use (fq468-head-accepted-row-is-indexed-by-the-prior-transfer-count
                  fq468-head-model-has-exactly-4019-rows fq468-head-first-row-sets-the-reference-basis
                  (:instance fq468-head-model-logit-is-in-order-at-every-vocabulary-index
                             (rank (len (fq468-head-argmax-observed-rows i k argmax outs)))))
            :in-theory (disable fq468-head-argmax-observed-rows fq468-head-row-take fq468-head-offered-row
                                fq468-head-model-logits fq468-head-model-basis hc-in-order-row logext nth)
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-head-greedy-window-appends-a-clock
   (implies (and (natp i) (natp k)
                 (fq468-head-greedy-window i k logits basis argmax outs)
                 (fq468-head-greedy-clock logits basis argmax (+ k (* 2 i)) outs))
            (fq468-head-greedy-window (+ 1 i) k logits basis argmax outs))
   :hints (("Goal" :induct (fq468-head-greedy-window i k logits basis argmax outs)
            :in-theory (disable fq468-head-greedy-clock))
           ("Subgoal *1/2" :expand ((fq468-head-greedy-window (+ 1 i) k logits basis argmax outs)))
           ("Subgoal *1/1" :expand ((fq468-head-greedy-window 1 k logits basis argmax outs))))
   :rule-classes nil))

(defthm fq468-head-model-transcript-establishes-the-ordered-greedy-scan
  (let* ((logits (fq468-head-model-logits xs input-exp image))
         (basis (fq468-head-model-basis input-exp))
         (end (+ k (* 2 i)))
         (accepted (len (fq468-head-argmax-observed-rows i k argmax outs))))
    (implies (and (natp i) (natp n) (<= i n) (natp k)
                  (equal (fq468-projection-tile-pin 'phase argmax k outs) 1)
                  (equal (fq468-projection-tile-pin 'expected-row argmax k outs) 0)
                  (fq468-head-selector-window i k argmax outs)
                  (equal (fq468-head-argmax-observed-rows n k argmax outs) logits)
                  (signed-byte-p 8 input-exp) (<= -101 input-exp)
                  (fq468-head-image-has-pinned-tied-regions image))
             (and (fq468-head-selector-cursor accepted basis argmax end outs)
                  (fq468-head-greedy-window i k logits basis argmax outs))))
  :hints (("Goal" :induct (fq468-head-selector-window i k argmax outs)
           :in-theory (disable fq468-head-selector-clock fq468-head-selector-cursor
                               fq468-head-greedy-clock fq468-head-greedy-window
                               fq468-head-model-logits fq468-head-model-basis
                               fq468-head-row-take fq468-head-offered-row
                               fq468-head-argmax-observed-rows hc-in-order-row nth logext)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-head-selector-transcript-qualifies-every-accepted-score (i (1- i)))
                 (:instance fq468-head-selector-step-follows-the-qualified-transcript
                            (k (+ k (* 2 (1- i))))
                            (accepted (len (fq468-head-argmax-observed-rows (1- i) k argmax outs)))
                            (logits (fq468-head-model-logits xs input-exp image))
                            (basis (fq468-head-model-basis input-exp)))
                 (:instance fq468-head-greedy-window-appends-a-clock
                            (i (1- i)) (logits (fq468-head-model-logits xs input-exp image))
                            (basis (fq468-head-model-basis input-exp))))
           :expand ((fq468-head-argmax-observed-rows i k argmax outs)))
          ("Subgoal *1/1"
           :expand ((fq468-head-greedy-window i k (fq468-head-model-logits xs input-exp image)
                                              (fq468-head-model-basis input-exp) argmax outs)
                    (fq468-head-argmax-observed-rows i k argmax outs))
           :in-theory (enable fq468-head-selector-cursor fq468-head-accepted-rank fq468-head-scan-rank)))
  :rule-classes nil)
