; Original attention SCORE and MAX reads and retirements.
(in-package "ACL2")

(include-book "reference-fitted-scalar-contract" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-fitted-scratch-post-store" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reached-score-prefix" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reached-score-max-prefix" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom)
  tp-layer tp-attend tp-rope tp-project tp-head tp-position tp-rms tp-get tp-read tp-write
  tp-run-plan tp-run-block tp-decode tp-transaction tp-value s14-m1-op
  s14-reference-span s14-reference-span-is-the-m1-block-suffix s14-score-phase-state
  m5d-computational-prefix-at-site m5d-live-coordinate-p m5d-hardware-coordinate-p
  m5d-source-block m5d-fitted-prefix-transaction m5d-literal-site-decode m5d-layout (tau-system))))

(local
 (defthmd m5d-scratch-score-rescale-sites-use-three-literal-clocks
  (implies (and (member-equal pc '(44 45 46)) (m5d-live-coordinate-p pc age i j k ell pos limit))
    (and (natp ell) (< ell 5) (natp pos) (< pos 128) (natp i) (< i 8) (natp j) (<= j pos)
         (natp k) (natp (s14-score-slot-index i j pos))
         (equal (m5d-pc-index pc ell pos i j k) (+ (* 3 (s14-score-slot-index i j pos)) (- pc 44)))
         (equal (m5d-source-block pc ell pos) (nth 4 (tp-attend ell pos)))))
  :hints (("Goal" :cases ((equal pc 44) (equal pc 45))
    :in-theory (e/d (m5d-live-coordinate-p m5d-hardware-coordinate-p m5d-pc-index
                     m5d-flat-index m5d-pc-dim m5d-body-width m5d-within-block
                     m5d-source-block m5d-local-blocks m5d-region-blocks m5d-source-region
                     m5d-layout tp-layer tp-rms tp-project tp-rope tp-attend tp-block s14-score-slot-index)
                    (m5d-pc-slot))
    :do-not-induct t))))

(local
 (defthmd m5d-prior-score-scale-blocks-end-with-clear-and-dot
  (implies (member-equal pc '(44 45 46))
    (let ((a (tp-attend ell pos)))
      (and (equal (take (car (m5d-layout pc)) (m5d-region-blocks pc ell pos))
                  (append (take 15 (tp-layer ell pos))
                          (append (take 2 a) (list (nth 2 a) (nth 3 a)))))
           (equal (m5d-source-block pc ell pos) (nth 4 a)))))
  :hints (("Goal" :cases ((equal pc 44) (equal pc 45))
    :in-theory (enable m5d-source-block m5d-local-blocks m5d-region-blocks m5d-source-region
                       m5d-layout tp-layer tp-rms tp-project tp-rope tp-attend tp-block take nth nthcdr)
    :do-not-induct t))))

(local
 (defthmd m5d-canonical-rescale-prefix-starts-after-reached-score-dots
  (implies (and (member-equal pc '(44 45 46)) (natp pos))
    (equal (m5d-computational-prefix-at-site pc index ell pos rom tape)
           (s14-reference-span index 0 (nth 4 (tp-attend ell pos))
             (s14-reached-before-score-max ell pos rom tape) rom tape)))
  :hints (("Goal" :cases ((equal pc 44) (equal pc 45))
    :use (m5d-prior-score-scale-blocks-end-with-clear-and-dot
          m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region)
    :expand ((:free (a b st) (tp-run-plan (list a b) st rom tape))
             (:free (b st) (tp-run-plan (list b) st rom tape))
             (:free (st) (tp-run-plan nil st rom tape)))
    :in-theory (e/d (m5d-run-plan-append s14-reached-score-entry s14-reached-before-score-max
                     s14-reached-attention-entry s14-layer-before-kv s14-m1-layer-state
                     s14-score-phase-state s14-score-phase-block)
                    (tp-run-plan take m5d-layout m5d-region-blocks))
    :do-not-induct t))))

(local
 (defthmd m5d-score-scale-row-still-has-the-original-signed40-dot
  (let* ((n (s14-score-slot-index i j pos))
         (base (s14-reached-before-score-max ell pos rom tape))
         (row (s14-reference-span (* 3 n) 0 (nth 4 (tp-attend ell pos)) base rom tape)))
    (implies (and (natp i) (< i 8) (natp j) (<= j pos) (natp ell) (< ell 5)
                  (natp pos) (< pos 128))
      (signed-byte-p 40 (tp-read (list :score i j) row rom tape))))
  :hints (("Goal"
    :use ((:instance s14-all-reached-score-dots-and-rescaled-writes-fit-with-no-data-premises (h i))
          (:instance s14-real-score-cells-follow-the-original-program-order
            (phase :scale) (n (s14-score-slot-index i j pos)) (r 0)
            (ram (s14-reached-before-score-max ell pos rom tape)))
          (:instance s14-real-score-cells-act-independently-on-all-head-time-pairs
            (phase :scale) (n (s14-score-slot-index i j pos)) (q (s14-score-slot-index i j pos)) (r 0)
            (ram (s14-reached-before-score-max ell pos rom tape)))
          (:instance s14-row-major-digits (cols (1+ pos)) (r i)))
    :in-theory (e/d (s14-score-phase-block s14-score-phase-width s14-reached-before-score-max
                     s14-score-slot-index s14-score-head s14-score-time)
                    (floor mod signed-byte-p s14-run-score-cells))
    :nonlinearp t :do-not-induct t))))

(local
 (defthmd m5d-the-first-three-attention-blocks-end-by-clearing-the-score-bank
   (let ((blocks (tp-attend ell pos)))
     (equal (take 3 blocks) (append (take 2 blocks) (list (nth 2 blocks)))))
   :hints (("Goal" :in-theory (enable tp-attend tp-block take nth)
     :do-not-induct t))))

(local
 (defthmd m5d-score-readers-start-at-the-proved-attention-phase-entries
   (implies (natp pos)
     (let* ((attend (tp-attend ell pos))
            (score-entry (s14-reached-score-entry ell pos rom tape))
            (prob-entry (s14-reached-probability-entry ell pos rom tape)))
       (and (equal (m5d-computational-prefix-at-site 43 index ell pos rom tape)
                   (s14-reference-span index 0 (nth 3 attend)
                     (s14-score-phase-state :clear ell pos score-entry rom tape) rom tape))
            (equal (m5d-computational-prefix-at-site 47 index ell pos rom tape)
                   (s14-reference-span index 0 (nth 5 attend) prob-entry rom tape)))))
   :hints (("Goal"
     :use ((:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
             (pc 43))
           (:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
             (pc 47))
           m5d-score-mac-and-probability-difference-use-the-original-blocks
           m5d-the-first-three-attention-blocks-end-by-clearing-the-score-bank)
     :expand ((:free (block ram) (tp-run-plan (list block) ram rom tape))
              (:free (ram) (tp-run-plan nil ram rom tape)))
     :in-theory (e/d (m5d-run-plan-append s14-layer-before-kv s14-reached-attention-entry
                      s14-reached-score-entry s14-reached-probability-entry s14-attention-before-prob
                      s14-score-phase-state s14-score-phase-block)
                     (m5d-region-blocks m5d-source-block))
     :do-not-induct t))))

(local
 (defthmd m5d-scratch-score-mac-post-prefix-is-signed40
  (implies (m5d-live-coordinate-p 43 age i j k ell pos limit)
    (signed-byte-p 40
      (tp-read (list :score i j)
        (m5d-computational-prefix-at-site 43 (1+ (m5d-pc-index 43 ell pos i j k)) ell pos rom tape)
        rom tape)))
  :hints (("Goal"
    :use ((:instance m5d-live-score-readers-use-the-selected-head-time-and-dot-coordinate (pc 43))
          (:instance m5d-score-readers-start-at-the-proved-attention-phase-entries
            (index (1+ (m5d-pc-index 43 ell pos i j k))))
          (:instance s14-every-score-dot-retirement-at-a-reached-head-and-causal-time-fits-the-score-bank
            (h i) (n (1+ k)))
          (:instance s14-reference-span-split
            (n (s14-att-mac-index i j 0 pos)) (m (1+ k)) (i 0) (block (nth 3 (tp-attend ell pos)))
            (ram (s14-score-phase-state :clear ell pos (s14-reached-score-entry ell pos rom tape) rom tape))))
    :in-theory (e/d (s14-real-score-mac-row-start s14-att-mac-index s14-score-slot-index)
                    (m5d-pc-index s14-reference-span s14-reached-score-entry signed-byte-p))
    :do-not-induct t))))

(local
 (defthmd m5d-scratch-score-scale-after-row-has-the-original-signed40-result
  (let* ((n (s14-score-slot-index i j pos))
         (base (s14-reached-before-score-max ell pos rom tape))
         (blk (nth 4 (tp-attend ell pos)))
         (post (s14-reference-span (+ 2 (* 3 n)) 0 blk base rom tape)))
    (implies (and (natp i) (< i 8) (natp j) (<= j pos) (natp ell) (< ell 5)
                  (natp pos) (< pos 128))
      (signed-byte-p 40 (tp-read (list :score i j) post rom tape))))
  :hints (("Goal"
    :use ((:instance s14-all-reached-score-dots-and-rescaled-writes-fit-with-no-data-premises (h i))
          (:instance s14-real-score-cells-follow-the-original-program-order
            (phase :scale) (n (s14-score-slot-index i j pos)) (r 0)
            (ram (s14-reached-before-score-max ell pos rom tape)))
          (:instance s14-real-score-cells-act-independently-on-all-head-time-pairs
            (phase :scale) (n (s14-score-slot-index i j pos)) (q (s14-score-slot-index i j pos)) (r 0)
            (ram (s14-reached-before-score-max ell pos rom tape)))
          (:instance s14-reference-span-split
            (n (* 3 (s14-score-slot-index i j pos))) (m 2) (i 0)
            (block (nth 4 (tp-attend ell pos))) (ram (s14-reached-before-score-max ell pos rom tape)))
          (:instance s14-row-major-digits (cols (1+ pos)) (r i))
          (:instance s14-row-major-digits (cols 3) (r (s14-score-slot-index i j pos)) (j 0))
          (:instance s14-row-major-digits (cols 3) (r (s14-score-slot-index i j pos)) (j 1)))
    :expand ((:free (idx bl st) (s14-reference-span 2 idx bl st rom tape))
             (:free (idx bl st) (s14-reference-span 1 idx bl st rom tape)))
    :in-theory (e/d (s14-score-phase-block s14-score-phase-width s14-reached-before-score-max
                     s14-score-slot-index s14-score-head s14-score-time s14-scaled-score
                     s14-m1-op tp-value tp-attend tp-block tp-decode tp-loop-env tp-product
                     tp-transaction tp-args tp-address tp-index tp-indices
                     m5d-read-a-scalar-after-an-original-write s14-scratch-read-after-real-m1-write)
                    (round floor mod signed-byte-p s14-run-score-cells))
    :nonlinearp t :do-not-induct t))))

(local
 (defthmd m5d-scratch-score-scale-and-max-retain-the-typed-post-prefix
  (let* ((index (m5d-pc-index pc ell pos i j k))
         (ram (m5d-computational-prefix-at-site pc (1+ index) ell pos rom tape)))
    (implies (and (member-eq pc '(45 46)) (m5d-live-coordinate-p pc age i j k ell pos limit))
      (and (natp index)
           (if (equal pc 45)
               (signed-byte-p 40 (tp-read (list :score i j) ram rom tape))
             (signed-byte-p 48 (tp-read (list :max i) ram rom tape))))))
  :hints (("Goal" :cases ((equal pc 45))
    :use (m5d-scratch-score-rescale-sites-use-three-literal-clocks
          (:instance m5d-canonical-rescale-prefix-starts-after-reached-score-dots
            (index (1+ (m5d-pc-index pc ell pos i j k))))
          m5d-scratch-score-scale-after-row-has-the-original-signed40-result
          (:instance s14-every-reached-score-max-retirement-including-its-sentinel-fits-the-signed48-head-bank
            (h i) (n (1+ (s14-score-slot-index i j pos)))))
    :in-theory (e/d (s14-score-maximum-prefix s14-score-slot-index)
                    (m5d-pc-index s14-reached-before-score-max signed-byte-p))
    :nonlinearp t :do-not-induct t))))

(local
 (defthmd m5d-scratch-score-literal-store-address-and-integer-value
  (let* ((tx (tp-transaction (m5d-literal-site-decode pc i j k ell pos) ram rom tape)))
    (implies (and (member-eq pc '(43 45 46)) (natp i) (natp j) (natp k) (natp ell) (natp pos))
      (and (equal (nth 2 tx) (if (equal pc 46) (list :max i) (list :score i j)))
           (integerp (nth 3 tx)))))
  :hints (("Goal" :cases ((equal pc 43) (equal pc 45) (equal pc 46))
    :in-theory (e/d (m5d-literal-site-decode m5d-loop-bindings m5d-source-block
                     m5d-within-block m5d-layout m5d-local-blocks m5d-region-blocks m5d-source-region
                     tp-layer tp-rms tp-project tp-rope tp-attend tp-block
                     tp-transaction tp-args tp-address tp-index tp-indices tp-get tp-value
                     s14-m1-op m5d-original-tp-read-is-integer)
                    (round floor mod tp-read))
    :do-not-induct t))))

(local
 (defthmd m5d-scratch-score-live-store-address-and-value
  (let ((tx (m5d-fitted-prefix-transaction pc i j k ell pos rom tape)))
    (implies (and (member-eq pc '(43 45 46))
                  (m5d-live-coordinate-p pc age i j k ell pos limit))
      (and (equal (nth 2 tx) (if (equal pc 46) (list :max i) (list :score i j)))
           (integerp (nth 3 tx)) (natp (m5d-pc-index pc ell pos i j k)))))
  :hints (("Goal" :cases ((equal pc 43) (equal pc 45) (equal pc 46))
    :use (m5d-live-prefix-transaction-is-the-literal-site-transaction
          (:instance m5d-scratch-score-literal-store-address-and-integer-value
            (ram (m5d-computational-prefix-at-site pc (m5d-pc-index pc ell pos i j k) ell pos rom tape)))
          (:instance m5d-live-score-readers-use-the-selected-head-time-and-dot-coordinate (pc 43))
          m5d-scratch-score-rescale-sites-use-three-literal-clocks
          m5d-live-index-and-slot-of-current-plan)
    :in-theory (union-theories '(m5d-live-law member-equal (:e member-equal)) (theory 'minimal-theory))
    :do-not-induct t))))

(defthmd m5d-fitted-score-and-max-scratch-retirements-fit
  (implies (and (member-eq pc '(43 45 46))
                (m5d-live-coordinate-p pc age i j k ell pos limit))
    (m5d-scratch-write-fits
      (m5d-fitted-prefix-transaction pc i j k ell pos (stories260k-fixed-rom) tape)))
  :hints (("Goal" :cases ((equal pc 43) (equal pc 45) (equal pc 46))
    :use ((:instance m5d-scratch-score-live-store-address-and-value (rom (stories260k-fixed-rom)))
          (:instance m5d-scratch-score-mac-post-prefix-is-signed40 (rom (stories260k-fixed-rom)))
          (:instance m5d-scratch-score-scale-and-max-retain-the-typed-post-prefix (rom (stories260k-fixed-rom)))
          (:instance m5d-fitted-scratch-writeback-matches-its-next-prefix-cell (rom (stories260k-fixed-rom))))
    :in-theory (union-theories '(m5d-scratch-write-fits m5d-scratch-value-fits m5d-scratch-type nth (:e nth)
                     (:e m5d-scratch-type) member-equal (:e member-equal) car-cons cdr-cons (:e equal))
                    (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
