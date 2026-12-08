(in-package "ACL2")

(include-book "stage-47/reference-fitted-scalar-attention/reference-fitted-scalar-attention" :dir :fit14-model-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthmd s260-split-rescale-rows-at-the-reached-score-cell
 (implies (and (natp n) (natp m) (natp r))
  (equal (s14-run-score-cells (+ n m) r :scale ell pos ram rom tape)
    (s14-run-score-cells m (+ r n) :scale ell pos
        (s14-run-score-cells n r :scale ell pos ram rom tape) rom tape)))
 :hints (("Goal" :induct (s14-run-score-cells n r :scale ell pos ram rom tape)
       :in-theory (e/d (s14-run-score-cells) (s14-score-phase-cell)))))
(defthmd s260-run-all-rescales-reaches-probability-entry
 (implies (and (natp pos) (natp ell)) (equal (s14-run-score-cells (* 8 (1+ pos)) 0 :scale ell pos
    (s14-reached-before-score-max ell pos rom tape) rom tape) (s14-reached-probability-entry ell pos rom tape)))
 :hints (("Goal" :use ((:instance s14-real-score-cells-follow-the-original-program-order (phase :scale) (n (* 8 (1+ pos))) (r 0)
              (ram (s14-reached-before-score-max ell pos rom tape))) s14-score-rescale-finishes-at-the-real-probability-entry)
      :in-theory (e/d (s14-score-phase-width s14-score-phase-state s14-reference-span-is-the-m1-block-suffix)
        (tp-read tp-count tp-run-block tp-run-plan tp-attend s14-reference-span s14-score-phase-block s14-run-score-cells
          s14-reached-before-score-max s14-reached-probability-entry s14-reached-score-entry)) :do-not-induct t)))
(defthmd s260-partial-head-maximum-fits-its-48-bit-bank-throughout-rescaling
 (let* ((total (* 8 (1+ pos))) (start (s14-reached-before-score-max ell pos rom tape))
        (row (s14-run-score-cells n 0 :scale ell pos start rom tape))
        (value (tp-read (list :max h) row rom tape)))
  (implies (and (natp h) (< h 8) (natp ell) (< ell 5) (natp pos) (< pos 128)
        (natp n) (<= n total)) (signed-byte-p 48 value)))
 :hints (("Goal"
     :use (s14-reached-initial-head-maximum-is-the-real-sentinel
       (:instance s14-real-head-maximum-only-increases-during-rescale
          (r 0) (ram (s14-reached-before-score-max ell pos rom tape)))
       (:instance s14-real-head-maximum-only-increases-during-rescale
          (r n) (n (- (* 8 (1+ pos)) n)) (ram (s14-run-score-cells n 0 :scale ell pos (s14-reached-before-score-max ell pos rom tape) rom tape)))
       (:instance s260-split-rescale-rows-at-the-reached-score-cell (r 0) (m (- (* 8 (1+ pos)) n)) (ram (s14-reached-before-score-max ell pos rom tape)))
       s260-run-all-rescales-reaches-probability-entry
       (:instance s14-every-reached-head-max-bounds-the-score-within-the-fitted-width (j 0)))
     :in-theory (e/d (signed-byte-p integer-range-p s14-mag-at-most s14-integer-between)
        (tp-read s14-run-score-cells s14-reached-probability-entry s14-reached-before-score-max))
     :do-not-induct t)))

(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom)
  tp-layer tp-attend tp-rope tp-project tp-head tp-position tp-rms tp-get tp-read tp-write
  tp-run-plan tp-run-block tp-decode tp-transaction tp-value s14-m1-op
  s14-reference-span s14-reference-span-is-the-m1-block-suffix s14-score-phase-state
  m5d-computational-prefix-at-site m5d-live-coordinate-p m5d-hardware-coordinate-p
  m5d-source-block m5d-fitted-prefix-transaction m5d-literal-site-decode m5d-layout (tau-system))))
; The layout and prefix arguments extend the released reference-fitted-scalar-attention
; book to the head-maximum instruction. The two-write calculation specializes
; the three-write score-row proof to the inputs before the final operation.
(local
 (defthmd s260-score-scale-sites-use-the-real-three-row-clocks
  (implies (and (member-equal pc '(44 45 46)) (m5d-live-coordinate-p pc age i j k ell pos limit))
    (and (natp ell) (< ell 5) (natp pos) (< pos 128) (natp i) (< i 8) (natp j) (<= j pos)
         (natp (s14-score-slot-index i j pos))
         (equal (m5d-pc-index pc ell pos i j k) (+ (* 3 (s14-score-slot-index i j pos)) (- pc 44)))
         (equal (m5d-source-block pc ell pos) (nth 4 (tp-attend ell pos)))))
  :hints (("Goal" :cases ((equal pc 44) (equal pc 45) (equal pc 46))
    :in-theory (e/d (m5d-live-coordinate-p m5d-hardware-coordinate-p m5d-pc-index
                     m5d-flat-index m5d-pc-dim m5d-body-width m5d-within-block
                     m5d-source-block m5d-local-blocks m5d-region-blocks m5d-source-region
                     m5d-layout tp-layer tp-rms tp-project tp-rope tp-attend tp-block s14-score-slot-index)
                    (m5d-pc-slot))
    :do-not-induct t))))

(local
 (defthmd s260-prior-score-scale-blocks-end-with-clear-and-dot
  (implies (member-equal pc '(44 45 46))
    (let ((a (tp-attend ell pos)))
      (and (equal (take (car (m5d-layout pc)) (m5d-region-blocks pc ell pos))
                  (append (take 15 (tp-layer ell pos))
                          (append (take 2 a) (list (nth 2 a) (nth 3 a)))))
           (equal (m5d-source-block pc ell pos) (nth 4 a)))))
  :hints (("Goal" :cases ((equal pc 44) (equal pc 45) (equal pc 46))
    :in-theory (enable m5d-source-block m5d-local-blocks m5d-region-blocks m5d-source-region
                       m5d-layout tp-layer tp-rms tp-project tp-rope tp-attend tp-block take nth nthcdr)
    :do-not-induct t))))

(local
 (defthmd s260-canonical-rescale-prefix-starts-after-reached-score-dots
  (implies (and (member-equal pc '(44 45 46)) (natp pos))
    (equal (m5d-computational-prefix-at-site pc index ell pos rom tape)
           (s14-reference-span index 0 (nth 4 (tp-attend ell pos))
             (s14-reached-before-score-max ell pos rom tape) rom tape)))
  :hints (("Goal" :cases ((equal pc 44) (equal pc 45) (equal pc 46))
    :use (s260-prior-score-scale-blocks-end-with-clear-and-dot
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
 (defthmd s260-the-scaled-read-of-this-dot-fits-the-score-word
  (let* ((n (s14-score-slot-index i j pos))
         (base (s14-reached-before-score-max ell pos rom tape))
         (row (s14-reference-span (* 3 n) 0 (nth 4 (tp-attend ell pos)) base rom tape)))
    (implies (and (natp i) (< i 8) (natp j) (<= j pos) (natp ell) (< ell 5)
                  (natp pos) (< pos 128))
      (and (signed-byte-p 40 (tp-read (list :score i j) row rom tape))
           (signed-byte-p 40 (s14-scaled-score (tp-read (list :score i j) row rom tape))))))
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
                    (floor mod signed-byte-p s14-scaled-score s14-run-score-cells))
    :nonlinearp t :do-not-induct t))))

(defthmd s260-the-first-two-rescale-operations-store-the-reached-score
 (implies (and (natp pos) (natp h) (natp j) (<= j pos))
  (let* ((block (nth 4 (tp-attend ell pos))) (key (list :score h j))
        (dot (tp-read key ram rom tape)) (product (s14-m1-op :mul dot 11585 0)))
    (equal (s14-reference-span 2 (* 3 (s14-score-slot-index h j pos)) block ram rom tape)
           (tp-write key (s14-scaled-score dot) (tp-write '(:a) product ram)))))
 :hints (("Goal" :use ((:instance s14-row-major-digits (r h) (cols (1+ pos)))
                      (:instance s14-row-major-digits (r (+ j (* h (1+ pos)))) (cols 3) (j 0))
                      (:instance s14-row-major-digits (r (+ j (* h (1+ pos)))) (cols 3) (j 1))
                      (:instance s14-row-major-digits (r (+ j (* h (1+ pos)))) (cols 3) (j 2)))
    :expand ((:free (idx bl st) (s14-reference-span 3 idx bl st rom tape))
             (:free (idx bl st) (s14-reference-span 2 idx bl st rom tape))
             (:free (idx bl st) (s14-reference-span 1 idx bl st rom tape)))
    :in-theory (e/d (s14-score-slot-index s14-scaled-score s14-m1-op tp-value tp-attend tp-block tp-transaction tp-decode tp-index tp-args
                      tp-loop-env tp-get tp-address tp-indices tp-product) (tp-read tp-write floor mod round))
    :nonlinearp t :do-not-induct t)))

(defthmd s260-the-score-row-index-is-below-the-total
 (implies (and (natp h) (< h 8) (natp j) (natp pos) (<= j pos))
    (and (natp (s14-score-slot-index h j pos)) (< (s14-score-slot-index h j pos) (* 8 (1+ pos)))))
 :hints (("Goal" :in-theory (enable s14-score-slot-index natp) :nonlinearp t)))
(defthmd s260-head-maximum-at-the-start-of-every-live-score-row-fits
 (let* ((n (s14-score-slot-index h j pos)) (base (s14-reached-before-score-max ell pos rom tape))
        (row (s14-reference-span (* 3 n) 0 (nth 4 (tp-attend ell pos)) base rom tape)))
  (implies (and (natp h) (< h 8) (natp j) (<= j pos) (natp ell) (< ell 5) (natp pos) (< pos 128))
     (signed-byte-p 48 (tp-read (list :max h) row rom tape))))
 :hints (("Goal" :use (s260-the-score-row-index-is-below-the-total
     (:instance s260-partial-head-maximum-fits-its-48-bit-bank-throughout-rescaling (n (s14-score-slot-index h j pos)))
     (:instance s14-real-score-cells-follow-the-original-program-order
         (n (s14-score-slot-index h j pos)) (r 0) (phase :scale) (ram (s14-reached-before-score-max ell pos rom tape))))
   :in-theory (e/d (s14-score-phase-width s14-score-phase-block)
       (signed-byte-p s14-reference-span s14-run-score-cells s14-reached-before-score-max tp-read s14-score-slot-index tp-attend)) :do-not-induct t)))
(defthmd s260-head-maximum-inputs-after-the-first-two-writes
 (let* ((block (nth 4 (tp-attend ell pos))) (key (list :score h j))
        (dot (tp-read key ram rom tape))
        (pre (s14-reference-span 2 (* 3 (s14-score-slot-index h j pos)) block ram rom tape)))
  (implies (and (natp h) (natp j) (natp pos) (<= j pos) (integerp (s14-scaled-score dot)))
    (and (equal (tp-read (list :max h) pre rom tape) (tp-read (list :max h) ram rom tape))
         (equal (tp-read key pre rom tape) (s14-scaled-score dot)))))
 :hints (("Goal" :use s260-the-first-two-rescale-operations-store-the-reached-score
   :in-theory (e/d (s14-scratch-read-after-real-m1-write)
    (tp-read tp-write tp-attend s14-reference-span s14-score-slot-index s14-scaled-score s14-m1-op))
    :do-not-induct t)))
(defthmd s260-a-reached-head-maximum-instruction-reads-its-two-signed-source-words
 (let* ((ix (m5d-pc-index 46 ell pos i j k))
        (pre (m5d-computational-prefix-at-site 46 ix ell pos rom tape)))
  (implies (m5d-live-coordinate-p 46 age i j k ell pos limit)
    (and (natp i) (natp j) (signed-byte-p 48 (tp-read (list :max i) pre rom tape))
                            (signed-byte-p 40 (tp-read (list :score i j) pre rom tape)))))
 :hints (("Goal" :use ((:instance s260-score-scale-sites-use-the-real-three-row-clocks (pc 46))
      (:instance s260-canonical-rescale-prefix-starts-after-reached-score-dots (pc 46) (index (m5d-pc-index 46 ell pos i j k)))
      (:instance s260-head-maximum-at-the-start-of-every-live-score-row-fits (h i))
      s260-the-scaled-read-of-this-dot-fits-the-score-word
      (:instance s14-reference-span-split (n (* 3 (s14-score-slot-index i j pos))) (m 2) (i 0)
          (block (nth 4 (tp-attend ell pos))) (ram (s14-reached-before-score-max ell pos rom tape)))
      (:instance s260-head-maximum-inputs-after-the-first-two-writes (h i)
        (ram (s14-reference-span (* 3 (s14-score-slot-index i j pos)) 0 (nth 4 (tp-attend ell pos))
             (s14-reached-before-score-max ell pos rom tape) rom tape))))
   :in-theory (disable signed-byte-p m5d-live-coordinate-p m5d-pc-index m5d-computational-prefix-at-site s14-score-slot-index
                 s14-reached-before-score-max tp-read s14-reference-span s14-scaled-score tp-attend)
   :do-not-induct t)))

(defthmd s260-a-reached-score-rescale-multiply-reads-the-original-signed-forty-bit-dot
 (let* ((ix (m5d-pc-index 44 ell pos i j k))
        (pre (m5d-computational-prefix-at-site 44 ix ell pos rom tape)))
  (implies (m5d-live-coordinate-p 44 age i j k ell pos limit)
    (and (natp i) (natp j) (signed-byte-p 40 (tp-read (list :score i j) pre rom tape)))))
 :hints (("Goal" :use ((:instance s260-score-scale-sites-use-the-real-three-row-clocks (pc 44))
      (:instance s260-canonical-rescale-prefix-starts-after-reached-score-dots (pc 44) (index (m5d-pc-index 44 ell pos i j k)))
      s260-the-scaled-read-of-this-dot-fits-the-score-word)
    :in-theory (disable m5d-live-coordinate-p s14-reference-span m5d-pc-index m5d-computational-prefix-at-site tp-read
         s14-reached-before-score-max tp-attend s14-score-slot-index signed-byte-p) :do-not-induct t)))
