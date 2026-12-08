(in-package "ACL2")

(include-book "stage-47/reference-fitted-scalar-attention/reference-fitted-scalar-attention" :dir :fit14-model-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom) tp-read tp-write tp-run-plan s14-reference-span tp-attend s14-prob-phase s14-prob-heads s14-exp-selected-by-score s14-probability-three-writes s14-reached-probability-entry (tau-system))))
(defthmd s260-each-selected-probability-is-positive-and-fits-signed32
 (let ((p (s14-exp-selected-by-score h j ram (stories260k-fixed-rom) tape)))
    (and (integerp p) (< 0 p) (<= p 1073741824) (signed-byte-p 32 p)))
 :hints (("Goal" :use (s14-actual-score-chooses-positive-m2-probability)
    :in-theory (e/d (s14-probability-p s14-integer-between signed-byte-p integer-range-p) (s14-actual-score-chooses-positive-m2-probability)))))
(defthmd s260-one-row-increases-its-head-sum-by-the-trained-probability
 (let* ((rom (stories260k-fixed-rom)) (x (tp-read (list :sum h) ram rom tape)) (p (s14-exp-selected-by-score h j ram rom tape))
        (next (s14-probability-three-writes h j ram rom tape)))
  (equal (tp-read (list :sum h) next rom tape) (+ x p)))
 :hints (("Goal" :use ((:instance s14-probability-cell-retains-sources (hh h) (rom (stories260k-fixed-rom))) s260-each-selected-probability-is-positive-and-fits-signed32)
    :in-theory (e/d (s14-m1-op tp-value) (s14-probability-cell-retains-sources)) :do-not-induct t)))
(defthmd s260-partial-probability-sum-adds-at-most-one-q30-unit-per-time
 (let* ((rom (stories260k-fixed-rom)) (x (tp-read (list :sum h) ram rom tape))
        (out (s14-prob-phase n j h ram rom tape)) (sum (tp-read (list :sum h) out rom tape)))
    (implies (natp n) (and (<= x sum) (<= sum (+ x (* n 1073741824))))))
 :hints (("Goal" :induct (s14-prob-phase n j h ram (stories260k-fixed-rom) tape)
    :in-theory (e/d (s14-prob-phase) (s14-probability-three-writes tp-read s14-exp-selected-by-score)))
   ("Subgoal *1/2" :use (s260-one-row-increases-its-head-sum-by-the-trained-probability s260-each-selected-probability-is-positive-and-fits-signed32)
    :expand ((s14-prob-phase n j h ram (stories260k-fixed-rom) tape))
    :in-theory (disable s14-probability-cell-retains-sources s14-probability-three-writes tp-read s14-exp-selected-by-score) :do-not-induct t)))

(defthmd s260-an-untouched-head-starts-its-probabilities-with-a-zero-sum
 (let* ((base (s14-reached-probability-entry ell pos rom tape)) (earlier (s14-prob-heads h 0 (1+ pos) base rom tape)))
   (implies (and (natp h) (< h 8) (natp pos))
     (equal (tp-read (list :sum h) earlier rom tape) 0)))
 :hints (("Goal" :use ((:instance s14-probability-head-writes-are-disjoint (n h) (hh h) (h 0) (times (1+ pos))
         (ram (s14-reached-probability-entry ell pos rom tape)) (k 0))
       (:instance s14-attention-initial-state-has-zero-sums-at-the-lut-block (ram (s14-reached-attention-entry ell pos rom tape))))
    :in-theory (e/d (s14-reached-probability-entry) (s14-attention-before-prob s14-prob-heads tp-read s14-reached-attention-entry))
    :do-not-induct t)))
(defthmd s260-the-row-entry-follows-earlier-probability-heads-and-times
 (let* ((base (s14-reached-probability-entry ell pos rom tape)) (block (nth 5 (tp-attend ell pos)))
        (earlier (s14-prob-heads h 0 (1+ pos) base rom tape)))
   (implies (and (natp h) (natp j) (natp pos) (<= j pos))
     (equal (s14-reference-span (s14-att-prob-cell-index h j pos) 0 block base rom tape)
            (s14-prob-phase j 0 h earlier rom tape))))
 :hints (("Goal" :use ((:instance s14-probability-head-order-matches-the-read-write-block (n h) (h 0) (ram (s14-reached-probability-entry ell pos rom tape)))
      (:instance s14-one-head-score-lut-add-phase-is-a-real-m1-span (n j) (j 0) (ram (s14-prob-heads h 0 (1+ pos) (s14-reached-probability-entry ell pos rom tape) rom tape)))
      (:instance s14-reference-span-split (n (* 3 (1+ pos) h)) (m (* 3 j)) (i 0) (block (nth 5 (tp-attend ell pos))) (ram (s14-reached-probability-entry ell pos rom tape))))
    :in-theory (e/d (s14-att-prob-cell-index) (s14-reached-probability-entry s14-reference-span s14-prob-phase s14-prob-heads tp-attend))
    :nonlinearp t :do-not-induct t)))
(defthmd s260-the-current-head-sum-fits-its-bank-at-each-probability-row
 (let* ((rom (stories260k-fixed-rom)) (base (s14-reached-probability-entry ell pos rom tape))
        (row (s14-reference-span (s14-att-prob-cell-index h j pos) 0 (nth 5 (tp-attend ell pos)) base rom tape)))
   (implies (and (natp h) (< h 8) (natp j) (natp pos) (< pos 128) (<= j pos))
      (signed-byte-p 40 (tp-read (list :sum h) row rom tape))))
 :hints (("Goal" :use ((:instance s260-an-untouched-head-starts-its-probabilities-with-a-zero-sum (rom (stories260k-fixed-rom)))
       (:instance s260-the-row-entry-follows-earlier-probability-heads-and-times (rom (stories260k-fixed-rom)))
       (:instance s260-partial-probability-sum-adds-at-most-one-q30-unit-per-time (n j) (j 0)
         (ram (s14-prob-heads h 0 (1+ pos) (s14-reached-probability-entry ell pos (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape))))
   :in-theory (e/d (signed-byte-p integer-range-p) (s14-reference-span s14-prob-phase s14-prob-heads tp-attend s14-reached-probability-entry s14-att-prob-cell-index tp-read))
   :do-not-induct t)))

(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom)
  tp-layer tp-attend tp-rope tp-project tp-head tp-position tp-rms tp-get tp-read tp-write
  tp-run-plan tp-run-block tp-decode tp-transaction tp-value s14-m1-op
  s14-reference-span s14-reference-span-is-the-m1-block-suffix s14-score-phase-state
  m5d-computational-prefix-at-site m5d-live-coordinate-p m5d-hardware-coordinate-p
  m5d-source-block m5d-fitted-prefix-transaction m5d-literal-site-decode m5d-layout (tau-system))))
(local
 (defthmd s260-the-three-probability-instructions-share-a-head-and-time-index
  (implies (and (member-equal pc '(47 48 49)) (m5d-live-coordinate-p pc age i j k ell pos limit))
    (and (natp ell) (< ell 5) (natp pos) (< pos 128) (natp i) (< i 8) (natp j) (<= j pos)
         (natp (s14-att-prob-cell-index i j pos))
         (equal (m5d-pc-index pc ell pos i j k) (+ (s14-att-prob-cell-index i j pos) (- pc 47)))))
  :hints (("Goal" :cases ((equal pc 47) (equal pc 48) (equal pc 49))
    :in-theory (e/d (m5d-live-coordinate-p m5d-hardware-coordinate-p m5d-pc-index
                     m5d-flat-index m5d-pc-dim m5d-body-width m5d-within-block m5d-source-block m5d-local-blocks m5d-region-blocks
                     m5d-source-region m5d-layout tp-layer tp-rms tp-project tp-rope tp-attend tp-block s14-att-prob-cell-index)
                    (m5d-pc-slot)) :do-not-induct t))))
(local
 (defthmd s260-the-three-probability-instructions-share-the-same-initial-state
  (implies (member-equal pc '(47 48 49))
    (let ((a (tp-attend ell pos)))
       (and (equal (take (car (m5d-layout pc)) (m5d-region-blocks pc ell pos))
                   (append (take 15 (tp-layer ell pos)) (take 5 a)))
            (equal (m5d-source-block pc ell pos) (nth 5 a)))))
  :hints (("Goal" :cases ((equal pc 47) (equal pc 48) (equal pc 49))
    :in-theory (enable m5d-source-block m5d-local-blocks m5d-region-blocks m5d-source-region
                       m5d-layout tp-layer tp-rms tp-project tp-rope tp-attend tp-block take nth nthcdr)
    :do-not-induct t))))
(defthmd s260-the-reached-probability-program-runs-from-the-initialized-head-sums
 (implies (and (member-equal pc '(47 48 49)) (natp pos))
   (equal (m5d-computational-prefix-at-site pc index ell pos rom tape)
          (s14-reference-span index 0 (nth 5 (tp-attend ell pos)) (s14-reached-probability-entry ell pos rom tape) rom tape)))
 :hints (("Goal" :use (s260-the-three-probability-instructions-share-the-same-initial-state
        m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region)
    :in-theory (e/d (m5d-run-plan-append s14-layer-before-kv s14-reached-attention-entry s14-reached-probability-entry s14-attention-before-prob)
                   (m5d-region-blocks m5d-source-block tp-run-plan take tp-attend s14-reference-span m5d-layout)) :do-not-induct t)))

(defthmd s260-the-first-two-probability-operations-write-the-difference-and-trained-lookup
 (implies (and (natp pos) (natp h) (natp j) (<= j pos))
  (let* ((block (nth 5 (tp-attend ell pos))) (delta (s14-score-difference h j ram rom tape)) (p (s14-exp-selected-by-score h j ram rom tape)))
   (equal (s14-reference-span 2 (s14-att-prob-cell-index h j pos) block ram rom tape)
          (tp-write (list :prob h j) p (tp-write '(:a) delta ram)))))
 :hints (("Goal" :use ((:instance s14-row-major-digits (r h) (cols (1+ pos)))
              (:instance s14-row-major-digits (r (+ j (* h (1+ pos)))) (cols 3) (j 0))
              (:instance s14-row-major-digits (r (+ j (* h (1+ pos)))) (cols 3) (j 1)))
    :expand ((:free (i b st) (s14-reference-span 2 i b st rom tape))
             (:free (i b st) (s14-reference-span 1 i b st rom tape)))
    :in-theory (e/d (s14-score-difference s14-exp-selected-by-score s14-att-prob-cell-index tp-attend tp-block tp-transaction tp-decode tp-index tp-args tp-loop-env tp-get tp-address tp-indices tp-product tp-value s14-m1-op)
                    (tp-read tp-write mod floor))
    :nonlinearp t :do-not-induct t)))
(defthmd s260-two-probability-operations-preserve-the-sum-and-supply-the-fitted-probability
 (let* ((rom (stories260k-fixed-rom)) (out (s14-reference-span 2 (s14-att-prob-cell-index h j pos) (nth 5 (tp-attend ell pos)) ram rom tape)))
  (implies (and (natp pos) (natp h) (natp j) (<= j pos))
     (and (equal (tp-read (list :sum h) out rom tape) (tp-read (list :sum h) ram rom tape))
          (signed-byte-p 32 (tp-read (list :prob h j) out rom tape)))))
 :hints (("Goal" :use ((:instance s260-the-first-two-probability-operations-write-the-difference-and-trained-lookup (rom (stories260k-fixed-rom)))
       s260-each-selected-probability-is-positive-and-fits-signed32)
    :in-theory (e/d (s14-scratch-read-after-real-m1-write)
          (tp-read tp-write s14-reference-span tp-attend s14-att-prob-cell-index s14-exp-selected-by-score s14-score-difference)) :do-not-induct t)))
(defthmd s260-the-reached-head-sum-add-reads-the-partial-sum-and-its-trained-probability
 (let* ((rom (stories260k-fixed-rom)) (ix (m5d-pc-index 49 ell pos i j k))
        (pre (m5d-computational-prefix-at-site 49 ix ell pos rom tape)))
  (implies (m5d-live-coordinate-p 49 age i j k ell pos limit)
    (and (natp i) (natp j) (signed-byte-p 40 (tp-read (list :sum i) pre rom tape))
                            (signed-byte-p 32 (tp-read (list :prob i j) pre rom tape)))))
 :hints (("Goal" :use ((:instance s260-the-three-probability-instructions-share-a-head-and-time-index (pc 49))
      (:instance s260-the-reached-probability-program-runs-from-the-initialized-head-sums (pc 49) (index (m5d-pc-index 49 ell pos i j k)) (rom (stories260k-fixed-rom)))
      (:instance s260-the-current-head-sum-fits-its-bank-at-each-probability-row (h i))
      (:instance s14-reference-span-split (n (s14-att-prob-cell-index i j pos)) (m 2) (i 0) (rom (stories260k-fixed-rom))
          (block (nth 5 (tp-attend ell pos))) (ram (s14-reached-probability-entry ell pos (stories260k-fixed-rom) tape)))
      (:instance s260-two-probability-operations-preserve-the-sum-and-supply-the-fitted-probability (h i)
        (ram (s14-reference-span (s14-att-prob-cell-index i j pos) 0 (nth 5 (tp-attend ell pos)) (s14-reached-probability-entry ell pos (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape))))
    :in-theory (disable s14-reference-span s14-att-prob-cell-index m5d-pc-index m5d-computational-prefix-at-site m5d-live-coordinate-p tp-attend s14-reached-probability-entry tp-read signed-byte-p)
    :do-not-induct t)))
