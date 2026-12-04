; Original attention scalar scratch writes at rescale and EXP input.
(in-package "ACL2")

(include-book "reference-fitted-scalar-contract" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom)
  tp-layer tp-attend tp-rope tp-project tp-head tp-position tp-rms tp-get tp-read tp-write
  tp-run-plan tp-run-block tp-decode tp-transaction tp-value s14-m1-op
  s14-reference-span s14-reference-span-is-the-m1-block-suffix s14-score-phase-state
  m5d-computational-prefix-at-site m5d-live-coordinate-p m5d-hardware-coordinate-p
  m5d-source-block m5d-fitted-prefix-transaction m5d-literal-site-decode m5d-layout (tau-system))))

(local
 (defthmd m5d-score-scale-sites-use-the-real-two-scalar-clocks
  (implies (and (member-equal pc '(44 45)) (m5d-live-coordinate-p pc age i j k ell pos limit))
    (and (natp ell) (< ell 5) (natp pos) (< pos 128) (natp i) (< i 8) (natp j) (<= j pos)
         (natp (s14-score-slot-index i j pos))
         (equal (m5d-pc-index pc ell pos i j k) (+ (* 3 (s14-score-slot-index i j pos)) (- pc 44)))
         (equal (m5d-source-block pc ell pos) (nth 4 (tp-attend ell pos)))))
  :hints (("Goal" :cases ((equal pc 44))
    :in-theory (e/d (m5d-live-coordinate-p m5d-hardware-coordinate-p m5d-pc-index
                     m5d-flat-index m5d-pc-dim m5d-body-width m5d-within-block
                     m5d-source-block m5d-local-blocks m5d-region-blocks m5d-source-region
                     m5d-layout tp-layer tp-rms tp-project tp-rope tp-attend tp-block s14-score-slot-index)
                    (m5d-pc-slot))
    :do-not-induct t))))

(local
 (defthmd m5d-prior-score-scale-blocks-end-with-clear-and-dot
  (implies (member-equal pc '(44 45))
    (let ((a (tp-attend ell pos)))
      (and (equal (take (car (m5d-layout pc)) (m5d-region-blocks pc ell pos))
                  (append (take 15 (tp-layer ell pos))
                          (append (take 2 a) (list (nth 2 a) (nth 3 a)))))
           (equal (m5d-source-block pc ell pos) (nth 4 a)))))
  :hints (("Goal" :cases ((equal pc 44))
    :in-theory (enable m5d-source-block m5d-local-blocks m5d-region-blocks m5d-source-region
                       m5d-layout tp-layer tp-rms tp-project tp-rope tp-attend tp-block take nth nthcdr)
    :do-not-induct t))))

(local
 (defthmd m5d-canonical-rescale-prefix-starts-after-reached-score-dots
  (implies (and (member-equal pc '(44 45)) (natp pos))
    (equal (m5d-computational-prefix-at-site pc index ell pos rom tape)
           (s14-reference-span index 0 (nth 4 (tp-attend ell pos))
             (s14-reached-before-score-max ell pos rom tape) rom tape)))
  :hints (("Goal" :cases ((equal pc 44))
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
 (defthmd m5d-score-scaled-word-fits-the-original-64-bit-a-register
  (implies (signed-byte-p 40 dot) (signed-byte-p 64 (* 11585 dot)))
  :hints (("Goal" :in-theory (enable signed-byte-p integer-range-p)))))

(local
 (defthmd m5d-attention-rise-from-scale-multiply-to-constant-divide-fits
  (let* ((n (s14-score-slot-index i j pos))
         (off (- pc 44))
         (dec (m5d-literal-site-decode pc i j k ell pos))
         (ram (s14-reference-span off (* 3 n) (nth 4 (tp-attend ell pos)) row rom tape)))
    (implies (and (member-equal pc '(44 45)) (m5d-live-coordinate-p pc age i j k ell pos limit)
                  (signed-byte-p 40 (tp-read (list :score i j) row rom tape)))
      (m5d-original-scalar-transaction-fits (tp-transaction dec ram rom tape))))
  :hints (("Goal" :cases ((equal pc 44))
    :use (m5d-score-scale-sites-use-the-real-two-scalar-clocks
          (:instance s14-row-major-digits (r (s14-score-slot-index i j pos)) (cols 3) (j 0))
          (:instance s14-row-major-digits (r i) (cols (1+ pos)))
          (:instance m5d-score-scaled-word-fits-the-original-64-bit-a-register
            (dot (tp-read (list :score i j) row rom tape))))
    :expand ((:free (idx bl st) (s14-reference-span 1 idx bl st rom tape))
             (:free (idx bl st) (s14-reference-span 0 idx bl st rom tape)))
    :in-theory (e/d (m5d-original-scalar-transaction-fits m5d-original-scalar-arguments-fit
                     m5d-original-scalar-value-fits m5d-original-scalar-width
                     m5d-literal-site-decode m5d-loop-bindings m5d-source-block
                     m5d-within-block m5d-layout m5d-local-blocks m5d-region-blocks m5d-source-region
                     tp-layer tp-rms tp-project tp-rope tp-attend tp-block tp-decode tp-loop-env tp-product
                     tp-transaction tp-args
                     tp-address tp-index tp-indices tp-get tp-value s14-m1-op
                     m5d-read-a-scalar-after-an-original-write m5d-original-tp-read-is-integer
                     s14-score-slot-index)
                    (round floor mod tp-read tp-write signed-byte-p))
    :do-not-induct t))))

(defthmd m5d-fitted-score-scale-scalar-transactions-fit
  (implies (and (member-equal pc '(44 45)) (m5d-live-coordinate-p pc age i j k ell pos limit))
    (m5d-original-scalar-transaction-fits
      (m5d-fitted-prefix-transaction pc i j k ell pos (stories260k-fixed-rom) tape)))
  :hints (("Goal"
    :use (m5d-score-scale-sites-use-the-real-two-scalar-clocks
          (:instance m5d-canonical-rescale-prefix-starts-after-reached-score-dots
            (index (m5d-pc-index pc ell pos i j k)) (rom (stories260k-fixed-rom)))
          (:instance m5d-score-scale-row-still-has-the-original-signed40-dot (rom (stories260k-fixed-rom)))
          (:instance m5d-live-prefix-transaction-is-the-literal-site-transaction (rom (stories260k-fixed-rom)))
          (:instance s14-reference-span-split
            (n (* 3 (s14-score-slot-index i j pos))) (m (- pc 44)) (i 0)
            (block (nth 4 (tp-attend ell pos))) (rom (stories260k-fixed-rom))
            (ram (s14-reached-before-score-max ell pos (stories260k-fixed-rom) tape)))
          (:instance m5d-attention-rise-from-scale-multiply-to-constant-divide-fits
            (rom (stories260k-fixed-rom))
            (row (s14-reference-span (* 3 (s14-score-slot-index i j pos)) 0 (nth 4 (tp-attend ell pos))
                    (s14-reached-before-score-max ell pos (stories260k-fixed-rom) tape)
                    (stories260k-fixed-rom) tape))))
    :in-theory (disable s14-score-slot-index s14-reached-before-score-max signed-byte-p)
    :do-not-induct t)))

(local
 (defthmd m5d-lookup-and-difference-literal-scalar-transactions-fit
  (let ((dec (m5d-literal-site-decode pc i j k ell pos)))
    (implies (and (member-eq pc '(47 48)) (natp i) (natp j)
                  (if (equal pc 47)
                      (and (signed-byte-p 40 (tp-read (list :score i j) ram rom tape))
                           (signed-byte-p 48 (tp-read (list :max i) ram rom tape)))
                    (signed-byte-p 64 (tp-read '(:a) ram rom tape))))
      (m5d-original-scalar-transaction-fits (tp-transaction dec ram rom tape))))
  :hints (("Goal" :cases ((equal pc 47))
    :in-theory (enable m5d-original-scalar-transaction-fits m5d-original-scalar-arguments-fit
                       m5d-original-scalar-value-fits m5d-original-scalar-width
                       m5d-literal-site-decode m5d-loop-bindings m5d-source-block m5d-within-block
                       m5d-layout m5d-local-blocks m5d-region-blocks m5d-source-region
                       tp-layer tp-rms tp-project tp-rope tp-attend tp-block tp-decode tp-loop-env tp-product
                     tp-transaction tp-args
                       tp-address tp-index tp-indices tp-get tp-value signed-byte-p integer-range-p)
    :do-not-induct t))))

(defthmd m5d-fitted-attention-exp-scalar-transactions-fit
  (implies (and (member-equal pc '(47 48)) (m5d-live-coordinate-p pc age i j k ell pos limit))
    (m5d-original-scalar-transaction-fits
      (m5d-fitted-prefix-transaction pc i j k ell pos (stories260k-fixed-rom) tape)))
  :hints (("Goal" :cases ((equal pc 47))
    :use ((:instance m5d-live-prefix-transaction-is-the-literal-site-transaction (rom (stories260k-fixed-rom)))
          (:instance m5d-live-pc47-original-score-and-max-reads-fit-the-fitted-signed-lanes (rom (stories260k-fixed-rom)))
          (:instance m5d-fitted-pc48-prefix-a-fits-signed64 (rom (stories260k-fixed-rom)))
          (:instance m5d-lookup-and-difference-literal-scalar-transactions-fit
            (rom (stories260k-fixed-rom))
            (ram (m5d-computational-prefix-at-site pc (m5d-pc-index pc ell pos i j k) ell pos
                   (stories260k-fixed-rom) tape))))
    :in-theory (e/d (m5d-live-coordinate-p) (m5d-pc-dim m5d-pc-slot m5d-hardware-coordinate-p signed-byte-p))
    :do-not-induct t)))
