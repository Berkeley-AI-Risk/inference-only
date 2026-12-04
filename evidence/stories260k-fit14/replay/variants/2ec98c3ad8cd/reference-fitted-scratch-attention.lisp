; The original attention SUM addition, weighted MAC, and output division.
(in-package "ACL2")

(include-book "reference-fitted-scratch-post-store" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-fitted-scalar-contract" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reached-attention-prefix" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-fitted-attention-divisor" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom)
  tp-layer tp-attend tp-rope tp-project tp-head tp-position tp-rms tp-get tp-read tp-write
  tp-run-plan tp-run-block tp-count tp-decode tp-transaction tp-value s14-m1-op
  s14-reference-span s14-reference-span-is-the-m1-block-suffix s14-attention-score-suffix-state
  s14-reached-probability-entry s14-real-weighted-head-start s14-real-probability-head-start
  m5d-computational-prefix-at-site m5d-live-coordinate-p m5d-hardware-coordinate-p
  m5d-pc-index m5d-source-block m5d-fitted-prefix-transaction m5d-literal-site-decode m5d-layout
  signed-byte-p (tau-system))))

(local
 (defthmd m5d-scratch-attention-live-arithmetic-coordinates
  (implies (and (member-eq pc '(49 51 52)) (m5d-live-coordinate-p pc age i j k ell pos limit))
    (and (natp i) (< i (if (equal pc 52) 64 8))
         (natp j) (<= j pos) (natp k) (< k 8)
         (natp ell) (< ell 5) (natp pos) (< pos 128)
         (natp (m5d-pc-index pc ell pos i j k))
         (equal (m5d-pc-index pc ell pos i j k)
                (case pc (49 (+ 2 (s14-att-prob-cell-index i j pos)))
                         (51 (s14-att-mac-index i j k pos))
                         (t i)))))
  :hints (("Goal" :cases ((equal pc 49) (equal pc 51) (equal pc 52))
    :in-theory (e/d (m5d-live-coordinate-p m5d-hardware-coordinate-p m5d-pc-dim
                     m5d-pc-index m5d-flat-index m5d-within-block m5d-body-width
                     m5d-source-block m5d-layout m5d-region-blocks m5d-local-blocks m5d-source-region
                     tp-layer tp-rms tp-project tp-rope tp-attend tp-block s14-att-mac-index s14-att-prob-cell-index)
                    (m5d-pc-slot))
    :do-not-induct t))))

(local
 (defthmd m5d-scratch-attention-arithmetic-site-layout
  (implies (member-eq pc '(49 51 52))
    (let* ((blocks (tp-attend ell pos))
           (n (case pc (49 5) (51 7) (t 8))))
      (and (equal (m5d-source-block pc ell pos) (nth n blocks))
           (equal (take (car (m5d-layout pc)) (m5d-region-blocks pc ell pos))
                  (append (take 15 (tp-layer ell pos)) (take n blocks))))))
  :hints (("Goal" :cases ((equal pc 49) (equal pc 51) (equal pc 52))
    :in-theory (enable m5d-source-block m5d-layout m5d-region-blocks m5d-local-blocks m5d-source-region
                       tp-layer tp-rms tp-project tp-rope tp-attend tp-block take nth nthcdr)
    :do-not-induct t))))

(local
 (defthmd m5d-scratch-seven-attention-blocks-end-at-the-cleared-weighted-entry
  (equal (tp-run-plan (take 7 (tp-attend ell pos)) ram rom tape)
         (s14-attention-score-suffix-state 2 ell pos
           (s14-attention-before-prob ell pos ram rom tape) rom tape))
  :hints (("Goal"
    :expand ((:free (st) (s14-attention-score-suffix-state 2 ell pos st rom tape))
             (:free (st) (s14-attention-score-suffix-state 1 ell pos st rom tape))
             (:free (st) (s14-attention-score-suffix-state 0 ell pos st rom tape)))
    :in-theory (enable tp-attend tp-block s14-attention-before-prob tp-run-plan nth take)
    :do-not-induct t))))

(local
 (defthmd m5d-scratch-prob-and-mac-start-at-the-original-phase-prefixes
  (implies (and (member-eq pc '(49 51)) (natp pos))
    (let* ((entry (s14-reached-probability-entry ell pos rom tape))
           (a (tp-attend ell pos)))
      (equal (m5d-computational-prefix-at-site pc index ell pos rom tape)
             (if (equal pc 49)
                 (s14-reference-span index 0 (nth 5 a) entry rom tape)
               (s14-reference-span index 0 (nth 7 a)
                 (s14-attention-score-suffix-state 2 ell pos entry rom tape) rom tape)))))
  :hints (("Goal" :cases ((equal pc 49))
    :use (m5d-scratch-attention-arithmetic-site-layout
          m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region)
    :in-theory (e/d (m5d-run-plan-append s14-reached-probability-entry s14-reached-attention-entry
                     s14-layer-before-kv s14-attention-before-prob
                     m5d-scratch-seven-attention-blocks-end-at-the-cleared-weighted-entry)
                    (take m5d-region-blocks))
    :do-not-induct t))))

(local
 (defthmd m5d-scratch-attention-add-and-mac-post-prefix-bounds
  (let* ((rom (stories260k-fixed-rom)) (index (m5d-pc-index pc ell pos i j k))
         (ram (m5d-computational-prefix-at-site pc (1+ index) ell pos rom tape)))
    (implies (and (member-eq pc '(49 51)) (m5d-live-coordinate-p pc age i j k ell pos limit))
      (if (equal pc 49)
          (signed-byte-p 40 (tp-read (list :sum i) ram rom tape))
        (signed-byte-p 56 (tp-read (list :att (+ (* 8 i) k)) ram rom tape)))))
  :hints (("Goal" :cases ((equal pc 49))
    :use (m5d-scratch-attention-live-arithmetic-coordinates
          (:instance m5d-scratch-prob-and-mac-start-at-the-original-phase-prefixes
            (index (1+ (m5d-pc-index pc ell pos i j k))) (rom (stories260k-fixed-rom)))
          (:instance s14-every-reached-probability-add-retirement-writes-a-positive-signed40-prefix (h i))
          (:instance s14-every-actual-weighted-mac-retirement-writes-the-bounded-trained-prefix (h i))
          (:instance s14-reference-span-split
            (n (s14-att-prob-cell-index i 0 pos)) (m (* 3 (1+ j))) (i 0)
            (rom (stories260k-fixed-rom)) (block (nth 5 (tp-attend ell pos)))
            (ram (s14-reached-probability-entry ell pos (stories260k-fixed-rom) tape)))
          (:instance s14-reference-span-split
            (n (s14-att-mac-index i 0 0 pos)) (m (+ (* 8 j) 1 k)) (i 0)
            (rom (stories260k-fixed-rom)) (block (nth 7 (tp-attend ell pos)))
            (ram (s14-attention-score-suffix-state 2 ell pos
                   (s14-reached-probability-entry ell pos (stories260k-fixed-rom) tape)
                   (stories260k-fixed-rom) tape))))
    :in-theory (enable s14-att-prob-cell-index s14-att-mac-index
                       s14-real-probability-head-start s14-real-weighted-head-start)
    :do-not-induct t))))

(local (defthmd m5d-scratch-attention-coordinate-splits-into-head-and-lane
 (implies (and (natp i) (< i 64))
  (let ((h (floor i 8)) (k (mod i 8)))
   (and (natp h) (< h 8) (natp k) (< k 8) (equal (+ (* 8 h) k) i))))
 :hints (("Goal" :use ((:instance floor-bounded-by-/ (x i) (y 8))) :in-theory (e/d (mod) (floor))
                 :do-not-induct t))))
(local
 (defthmd m5d-scratch-attention-division-post-prefix-bound
  (let* ((rom (stories260k-fixed-rom)) (index (m5d-pc-index 52 ell pos i j k))
         (ram (m5d-computational-prefix-at-site 52 (1+ index) ell pos rom tape)))
    (implies (m5d-live-coordinate-p 52 age i j k ell pos limit)
      (signed-byte-p 16 (tp-read (list :att i) ram rom tape))))
  :hints (("Goal"
    :use ((:instance m5d-scratch-attention-live-arithmetic-coordinates (pc 52))
          m5d-scratch-attention-coordinate-splits-into-head-and-lane
          (:instance m5d-pc52-starts-at-the-proved-attention-division-prefix
            (index (1+ i)) (rom (stories260k-fixed-rom)))
          (:instance s14-trained-attention-div-and-output-widths-from-reset-no-data-premises
            (h (floor i 8)) (k (mod i 8)))
          (:instance s14-quantizing-attention-changes-only-addressed-lanes
            (n (1+ i)) (i 0) (q i) (rom (stories260k-fixed-rom))
            (ram (s14-attention-score-suffix-state 3 ell pos
                   (s14-reached-probability-entry ell pos (stories260k-fixed-rom) tape)
                   (stories260k-fixed-rom) tape))))
    :in-theory (e/d (m5d-attention-division-block s14-att-normalized-source)
                    (floor mod))
    :nonlinearp t :do-not-induct t))))

(local
 (defthmd m5d-scratch-attention-literal-store-address-and-integer
  (let ((tx (tp-transaction (m5d-literal-site-decode pc i j k ell pos) ram rom tape)))
    (implies (and (member-eq pc '(49 51 52))
                  (natp i) (natp j) (natp k) (natp ell) (natp pos))
      (and (equal (nth 2 tx)
                  (case pc (49 (list :sum i)) (51 (list :att (+ (* 8 i) k))) (t (list :att i))))
           (integerp (nth 3 tx)))))
  :hints (("Goal" :cases ((equal pc 49) (equal pc 51) (equal pc 52))
    :in-theory (e/d (m5d-literal-site-decode m5d-loop-bindings m5d-source-block
                     m5d-within-block m5d-layout m5d-local-blocks m5d-region-blocks m5d-source-region
                     tp-layer tp-rms tp-project tp-rope tp-attend tp-block tp-loop-env
                     tp-transaction tp-args tp-address tp-index tp-indices tp-get tp-value
                     s14-m1-op m5d-original-tp-read-is-integer)
                    (round floor mod tp-read))
    :do-not-induct t))))

(local
 (defthmd m5d-scratch-attention-fitted-store-address-and-integer
  (let ((tx (m5d-fitted-prefix-transaction pc i j k ell pos rom tape)))
    (implies (and (member-eq pc '(49 51 52)) (m5d-live-coordinate-p pc age i j k ell pos limit))
      (and (equal (nth 2 tx)
                  (case pc (49 (list :sum i)) (51 (list :att (+ (* 8 i) k))) (t (list :att i))))
           (integerp (nth 3 tx)) (natp (m5d-pc-index pc ell pos i j k)))))
  :hints (("Goal"
    :use (m5d-live-prefix-transaction-is-the-literal-site-transaction
          m5d-scratch-attention-live-arithmetic-coordinates
          (:instance m5d-scratch-attention-literal-store-address-and-integer
            (ram (m5d-computational-prefix-at-site pc (m5d-pc-index pc ell pos i j k) ell pos rom tape))))
    :in-theory (union-theories '(member-equal (:e member-equal) (:e equal)) (theory 'minimal-theory))
    :do-not-induct t))))

(local
 (defthmd m5d-scratch-a16-result-also-fits-an-attention-lane
  (implies (signed-byte-p 16 x) (signed-byte-p 56 x))
  :hints (("Goal" :in-theory (enable signed-byte-p integer-range-p)))))

(defthmd m5d-fitted-attention-sum-and-att-scratch-retirements-fit
  (implies (and (member-eq pc '(49 51 52))
                (m5d-live-coordinate-p pc age i j k ell pos limit))
    (m5d-scratch-write-fits
      (m5d-fitted-prefix-transaction pc i j k ell pos (stories260k-fixed-rom) tape)))
  :hints (("Goal" :cases ((equal pc 49) (equal pc 51) (equal pc 52))
    :use ((:instance m5d-scratch-attention-fitted-store-address-and-integer (rom (stories260k-fixed-rom)))
          m5d-scratch-attention-add-and-mac-post-prefix-bounds
          m5d-scratch-attention-division-post-prefix-bound
          (:instance m5d-fitted-scratch-writeback-matches-its-next-prefix-cell (rom (stories260k-fixed-rom))))
    :in-theory (union-theories '(m5d-scratch-write-fits m5d-scratch-value-fits m5d-scratch-type
                     m5d-scratch-a16-result-also-fits-an-attention-lane
                     (:e m5d-scratch-type) member-equal (:e member-equal) car-cons cdr-cons (:e equal))
                    (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
