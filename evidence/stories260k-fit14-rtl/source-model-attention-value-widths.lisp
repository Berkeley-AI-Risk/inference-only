(in-package "ACL2")

(include-book "source-model-attention-cache-widths" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom)
                           tp-read tp-run-block tp-run-plan tp-count tp-attend
                           s14-reference-span s14-reference-span-is-the-m1-block-suffix
                           s14-att-mac-index s14-attention-score-suffix-state
                           s14-reached-probability-entry s14-attention-pairs s14-dot-scan (tau-system))))

; The value MACs begin with cleared accumulators and trained probabilities.
; The reference prefix preserves those probabilities and accumulates only the
; earlier causal times for the current head and lane.

(defthmd s260-weighted-value-product-has-the-original-cleared-value-plan
  (let ((attend (tp-attend ell pos)))
    (and (equal (m5d-source-block 51 ell pos) (nth 7 attend))
         (equal (take (car (m5d-layout 51)) (m5d-region-blocks 51 ell pos))
                (append (take 15 (tp-layer ell pos)) (take 7 attend)))
         (equal (take 7 attend) (append (take 5 attend) (list (nth 5 attend) (nth 6 attend))))))
  :hints (("Goal" :in-theory (enable m5d-source-block m5d-region-blocks m5d-source-region
                                    m5d-layout m5d-local-blocks tp-attend tp-layer tp-project tp-rope tp-rms tp-block
                                    take nth nthcdr)
           :do-not-induct t)))

(defthmd s260-weighted-value-site-starts-at-the-cleared-attention-accumulator
  (implies (natp pos)
    (equal (m5d-computational-prefix-at-site 51 index ell pos rom tape)
           (s14-reference-span index 0 (nth 7 (tp-attend ell pos))
              (s14-attention-score-suffix-state 2 ell pos (s14-reached-probability-entry ell pos rom tape) rom tape)
              rom tape)))
  :hints (("Goal"
          :use ((:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region (pc 51))
                s260-weighted-value-product-has-the-original-cleared-value-plan)
          :expand ((:free (block rest ram) (tp-run-plan (cons block rest) ram rom tape))
                   (:free (ram) (tp-run-plan nil ram rom tape))
                   (:free (n ram) (s14-attention-score-suffix-state n ell pos ram rom tape)))
          :in-theory (enable m5d-run-plan-append s14-reached-probability-entry s14-attention-before-prob
                             s14-reached-attention-entry s14-layer-before-kv)
          :do-not-induct t)))

(defthmd s260-live-weighted-value-product-index-is-head-time-lane
  (implies (m5d-live-coordinate-p 51 age i j k ell pos limit)
    (and (natp i) (< i 8) (natp j) (<= j pos) (natp k) (< k 8)
         (natp pos) (< pos 128) (natp ell) (< ell 5)
         (equal (m5d-pc-index 51 ell pos i j k) (s14-att-mac-index i j k pos))))
  :hints (("Goal" :in-theory (enable m5d-live-coordinate-p m5d-hardware-coordinate-p m5d-pc-index
                                    m5d-flat-index m5d-body-width m5d-within-block m5d-layout
                                    m5d-pc-dim m5d-pc-slot m5d-source-block m5d-local-blocks m5d-region-blocks
                                    m5d-source-region tp-attend tp-layer tp-rms tp-project tp-rope tp-block s14-att-mac-index)
           :do-not-induct t)))

; Split the running product block at the beginning of the current head,
; the beginning of the current time, and the current lane.
(defthmd s260-a-weighted-value-product-prefix-splits-at-head-and-time
  (let* ((block (nth 7 (tp-attend ell pos)))
         (earlier-heads (s14-value-heads h 0 (1+ pos) ell ram rom tape))
         (earlier-times (s14-att-times j 0 h ell earlier-heads rom tape)))
    (implies (and (natp h) (natp j) (<= j pos) (natp k) (< k 8) (natp ell) (natp pos))
       (equal (s14-reference-span (s14-att-mac-index h j k pos) 0 block ram rom tape)
              (s14-att-lanes k 0 h j ell earlier-times rom tape))))
  :hints (("Goal"
           :use ((:instance s14-reference-span-split
                 (n (* 8 (1+ pos) h)) (m (+ (* 8 j) k)) (i 0) (block (nth 7 (tp-attend ell pos))))
                (:instance s14-reference-span-split
                 (n (* 8 j)) (m k) (i (* 8 (1+ pos) h)) (block (nth 7 (tp-attend ell pos)))
                 (ram (s14-value-heads h 0 (1+ pos) ell ram rom tape)))
                (:instance s14-value-head-order-matches-the-weighted-mac-block (n h) (h 0))
                (:instance s14-attention-time-loop-follows-the-real-mac-block-order
                  (n j) (j 0) (ram (s14-value-heads h 0 (1+ pos) ell ram rom tape)))
                (:instance s14-one-attention-time-is-eight-real-coordinate-macs
                  (n k) (k 0)
                  (ram (s14-att-times j 0 h ell (s14-value-heads h 0 (1+ pos) ell ram rom tape) rom tape))))
           :in-theory (e/d (s14-att-mac-index) (s14-value-heads s14-att-times s14-att-lanes))
           :nonlinearp t :do-not-induct t)))

(defun s260-attention-pair-index-induct (n j index)
  (if (or (zp n) (zp index)) j
    (s260-attention-pair-index-induct (1- n) (1+ j) (1- index))))

(defthmd s260-attention-pair-at-time-is-the-stored-probability
  (implies (and (natp j) (natp index) (< index (nfix n)))
           (equal (car (nth index (s14-attention-pairs n j h k ell ram rom tape)))
                  (tp-read (list :prob h (+ index j)) ram rom tape)))
  :hints (("Goal" :induct (s260-attention-pair-index-induct n j index)
           :in-theory (e/d (s260-attention-pair-index-induct s14-attention-pairs nth) (tp-read floor)))
          ("Subgoal *1/1" :expand (s14-attention-pairs n j h k ell ram rom tape)
           :do-not '(eliminate-destructors))))

(defthmd s260-shorter-attention-pair-list-is-the-prefix
  (implies (and (natp m) (<= m (nfix n)))
           (equal (take m (s14-attention-pairs n j h k ell ram rom tape))
                  (s14-attention-pairs m j h k ell ram rom tape)))
  :hints (("Goal" :induct (s260-attention-pair-index-induct n j m)
           :in-theory (e/d (s260-attention-pair-index-induct s14-attention-pairs take) (tp-read floor)))))

(defthmd s260-shorter-attention-pair-lists-retain-the-input-ranges
  (implies (and (natp m) (<= m (len pairs)) (s14-attention-inputsp pairs))
           (s14-attention-inputsp (take m pairs)))
  :hints (("Goal" :induct (take m pairs)
           :in-theory (e/d (s14-attention-inputsp take) (signed-byte-p s14-probability-p)))))

(defthmd s260-valid-attention-pairs-have-signed32-probabilities
  (implies (and (s14-attention-inputsp pairs) (natp i) (< i (len pairs)))
           (signed-byte-p 32 (car (nth i pairs))))
  :hints (("Goal" :induct (nth i pairs)
           :in-theory (enable s14-attention-inputsp s14-probability-p s14-integer-between
                              signed-byte-p integer-range-p))))

(defthmd s260-earlier-value-heads-times-and-lanes-frame-the-current-accumulator-and-probability
  (b* ((q (+ (* 8 h) k))
       (heads (s14-value-heads h 0 (1+ pos) ell ram rom tape))
       (times (s14-att-times j 0 h ell heads rom tape))
       (before-product (s14-att-lanes k 0 h j ell times rom tape)))
    (implies (and (natp h) (natp j) (<= j pos) (natp k) (< k 8) (natp pos))
             (and (equal (tp-read (list :att q) before-product rom tape)
                         (s14-dot-scan (s14-attention-pairs j 0 h k ell ram rom tape)
                                       (tp-read (list :att q) ram rom tape)))
                  (equal (tp-read (list :prob h j) before-product rom tape)
                         (tp-read (list :prob h j) ram rom tape)))))
  :hints (("Goal"
           :use ((:instance s14-att-lane-subrange-changes-exactly-the-selected-coordinates
                   (n k) (k 0) (q (+ (* 8 h) k)) (hh h) (jj j)
                   (ram (s14-att-times j 0 h ell (s14-value-heads h 0 (1+ pos) ell ram rom tape) rom tape)))
                 (:instance s14-many-attention-times-use-the-shared-stored-probabilities
                   (n j) (j 0) (q (+ (* 8 h) k)) (hh h) (channel k) (layer ell)
                   (t0 0) (cnt (1+ pos)) (ram (s14-value-heads h 0 (1+ pos) ell ram rom tape)))
                 (:instance s14-value-heads-compute-and-preserve-their-respective-coordinates
                   (n h) (h 0) (hh h) (times (1+ pos)))
                 (:instance s260-shorter-attention-pair-list-is-the-prefix
                   (m j) (n (1+ pos)) (j 0) (ram (s14-value-heads h 0 (1+ pos) ell ram rom tape)))
                 (:instance s260-shorter-attention-pair-list-is-the-prefix (m j) (n (1+ pos)) (j 0))
                 (:instance s260-attention-pair-at-time-is-the-stored-probability
                   (n (1+ pos)) (index j) (j 0) (ram (s14-value-heads h 0 (1+ pos) ell ram rom tape)))
                 (:instance s260-attention-pair-at-time-is-the-stored-probability (n (1+ pos)) (index j) (j 0))
                 (:instance s260-attention-pair-at-time-is-the-stored-probability
                   (n (1+ pos)) (index j) (j 0)
                   (ram (s14-att-times j 0 h ell (s14-value-heads h 0 (1+ pos) ell ram rom tape) rom tape))))
           :in-theory (e/d () (s14-value-heads s14-att-times s14-att-lanes s14-m1-op))
           :do-not-induct t)))

(defthmd s260-cleared-value-seed-has-zero-accumulator-and-trained-probabilities
  (b* ((rom (stories260k-fixed-rom))
       (start (s14-reached-probability-entry ell pos rom tape))
       (seed (s14-attention-score-suffix-state 2 ell pos start rom tape))
       (q (+ (* 8 h) k)))
    (implies (and (natp h) (< h 8) (natp k) (< k 8) (natp ell) (< ell 5) (natp pos) (< pos 128))
             (and (equal (tp-read (list :att q) seed rom tape) 0)
                  (s14-attention-inputsp (s14-attention-pairs (1+ pos) 0 h k ell seed rom tape)))))
  :hints (("Goal"
           :use ((:instance s14-model-reset-prefix-discharges-entire-causal-value-range
                   (n (1+ pos)) (j 0) (rom (stories260k-fixed-rom)))
                 (:instance s14-m2-attention-pairs-admissible-from-cached-value-widths
                   (n (1+ pos)) (j 0) (ram (s14-reached-probability-entry ell pos (stories260k-fixed-rom) tape)))
                 (:instance s14-full-real-lut-and-sum-block-shares-each-heads-stored-probabilities
                   (ram (s14-reached-probability-entry ell pos (stories260k-fixed-rom) tape)) (rom (stories260k-fixed-rom)))
                 (:instance s14-real-attention-clears-all-coordinates-before-weighted-macs
                   (q (+ (* 8 h) k)) (cnt (1+ pos)) (j 0) (rom (stories260k-fixed-rom))
                   (ram (s14-attention-score-suffix-state 1 ell pos
                          (s14-reached-probability-entry ell pos (stories260k-fixed-rom) tape)
                          (stories260k-fixed-rom) tape))))
           :expand ((:free (n ram rom) (s14-attention-score-suffix-state n ell pos ram rom tape)))
           :in-theory (disable s14-attention-model-pairs s14-attention-inputsp s14-cached-values-are-a16)
           :do-not-induct t)))

(defthmd s260-a-typed-attention-prefix-dot-fits-signed56
  (implies (and (natp n) (<= n 128) (natp j) (<= j n)
                (s14-attention-inputsp (s14-attention-pairs n 0 h k ell ram rom tape)))
           (signed-byte-p 56 (s14-dot-scan (s14-attention-pairs j 0 h k ell ram rom tape) 0)))
  :hints (("Goal" :cases ((zp j)) :do-not '(preprocess)
           :use ((:instance s260-shorter-attention-pair-list-is-the-prefix (m j) (j 0))
                 (:instance s260-shorter-attention-pair-lists-retain-the-input-ranges
                   (m j) (pairs (s14-attention-pairs n 0 h k ell ram rom tape)))
                 (:instance s14-m1-attention-prefix-and-normalized-coordinate-fit
                   (pairs (s14-attention-pairs j 0 h k ell ram rom tape))))
           :expand ((s14-attention-pairs j 0 h k ell ram rom tape)
                    (s14-dot-scan nil 0))
           :in-theory (e/d (s14-attention-pair-length) (s14-attention-inputsp signed-byte-p)))))

(defthmd s260-a-typed-attention-seed-has-signed32-probability-at-each-time
  (implies (and (natp n) (natp j) (< j n)
                (s14-attention-inputsp (s14-attention-pairs n 0 h k ell ram rom tape)))
           (signed-byte-p 32 (tp-read (list :prob h j) ram rom tape)))
  :hints (("Goal" :use
           ((:instance s260-valid-attention-pairs-have-signed32-probabilities
              (i j) (pairs (s14-attention-pairs n 0 h k ell ram rom tape)))
            (:instance s260-attention-pair-at-time-is-the-stored-probability (index j) (j 0)))
           :in-theory (e/d (s14-attention-pair-length) (s14-attention-inputsp signed-byte-p))
           :do-not-induct t)))

(defthmd s260-a-causal-time-is-in-the-fitted-attention-pair-list
  (implies (and (natp pos) (< pos 128) (natp j) (<= j pos))
           (and (natp (1+ pos)) (<= (1+ pos) 128) (< j (1+ pos)))))

(defthmd s260-weighted-value-product-at-each-site-draws-from-its-trained-prefix
  (b* ((rom (stories260k-fixed-rom))
       (idx (m5d-pc-index 51 ell pos i j k))
       (ram (m5d-computational-prefix-at-site 51 idx ell pos rom tape))
       (q (+ (* 8 i) k)))
    (implies (m5d-live-coordinate-p 51 age i j k ell pos limit)
             (and (signed-byte-p 56 (tp-read (list :att q) ram rom tape))
                  (signed-byte-p 32 (tp-read (list :prob i j) ram rom tape)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-live-weighted-value-product-index-is-head-time-lane
                 s260-a-causal-time-is-in-the-fitted-attention-pair-list
                 (:instance s260-weighted-value-site-starts-at-the-cleared-attention-accumulator
                   (index (m5d-pc-index 51 ell pos i j k)) (rom (stories260k-fixed-rom)))
                 (:instance s260-cleared-value-seed-has-zero-accumulator-and-trained-probabilities (h i))
                 (:instance s260-a-weighted-value-product-prefix-splits-at-head-and-time
                   (h i) (rom (stories260k-fixed-rom))
                   (ram (s14-attention-score-suffix-state 2 ell pos
                          (s14-reached-probability-entry ell pos (stories260k-fixed-rom) tape)
                          (stories260k-fixed-rom) tape)))
                 (:instance s260-earlier-value-heads-times-and-lanes-frame-the-current-accumulator-and-probability
                   (h i) (rom (stories260k-fixed-rom))
                   (ram (s14-attention-score-suffix-state 2 ell pos
                          (s14-reached-probability-entry ell pos (stories260k-fixed-rom) tape)
                          (stories260k-fixed-rom) tape)))
                 (:instance s260-a-typed-attention-prefix-dot-fits-signed56
                   (h i) (n (1+ pos)) (rom (stories260k-fixed-rom))
                   (ram (s14-attention-score-suffix-state 2 ell pos
                          (s14-reached-probability-entry ell pos (stories260k-fixed-rom) tape)
                          (stories260k-fixed-rom) tape)))
                 (:instance s260-a-typed-attention-seed-has-signed32-probability-at-each-time
                   (h i) (n (1+ pos)) (rom (stories260k-fixed-rom))
                   (ram (s14-attention-score-suffix-state 2 ell pos
                          (s14-reached-probability-entry ell pos (stories260k-fixed-rom) tape)
                          (stories260k-fixed-rom) tape))))
           :in-theory (union-theories
              '(fix (:e equal) (:e binary-+) (:e zp) (:e nfix)
                commutativity-of-+ associativity-of-+ unicity-of-0)
              (theory 'minimal-theory))
           :do-not-induct t)))
