; Original SwiGLU scalar reads and retirements, PCs 75 through 83.
(in-package "ACL2")

(include-book "reference-fitted-scalar-contract" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom)
  tp-layer tp-attend tp-rope tp-project tp-head tp-position tp-rms tp-get tp-read tp-write
  tp-run-plan tp-run-block tp-decode tp-transaction tp-value s14-m1-op
  s14-reference-span s14-reference-span-is-the-m1-block-suffix
  s14-reset-layer-entry s14-reached-swiglu-row s14-swiglu-block s14-swiglu-prefix s14-swiglu-exp-is-independent-of-scratch
  m5d-computational-prefix-at-site m5d-live-coordinate-p m5d-hardware-coordinate-p
  m5d-source-block m5d-fitted-prefix-transaction m5d-layout (tau-system))))

(local
 (defthmd m5d-scalar-swiglu-site-shape
  (implies (and (natp off) (< off 9))
    (let ((pc (+ 75 off)))
      (and (equal (m5d-source-block pc ell pos) (s14-swiglu-block ell pos))
           (equal (m5d-pc-index pc ell pos i 0 0) (+ off (* 9 i)))
           (equal (take (car (m5d-layout pc)) (m5d-region-blocks pc ell pos))
                  (take 38 (tp-layer ell pos))))))
  :hints (("Goal"
    :cases ((equal off 0) (equal off 1) (equal off 2) (equal off 3) (equal off 4)
            (equal off 5) (equal off 6) (equal off 7) (equal off 8))
    :in-theory (enable m5d-pc-index m5d-flat-index m5d-pc-dim m5d-source-block
                       m5d-within-block m5d-body-width m5d-layout m5d-local-blocks
                       m5d-region-blocks m5d-source-region tp-layer tp-rms tp-project
                       tp-rope tp-attend tp-block s14-swiglu-block nth nthcdr)
    :do-not-induct t))))

(local
 (defthm m5d-scalar-swiglu-live-coordinates
  (implies (and (natp off) (< off 9)
                (m5d-live-coordinate-p (+ 75 off) age i j k ell pos limit))
    (and (natp i) (< i 172) (equal j 0) (equal k 0) (natp ell) (natp pos)))
  :rule-classes nil
  :hints (("Goal" :use (m5d-scalar-swiglu-site-shape)
    :in-theory (e/d (m5d-live-coordinate-p m5d-hardware-coordinate-p m5d-pc-dim)
                   (m5d-pc-slot))
    :do-not-induct t))))

(local
 (defthmd m5d-scalar-swiglu-site-is-a-prefix-of-the-actual-row
  (let* ((rom (stories260k-fixed-rom))
         (pc (+ 75 off))
         (ix (m5d-pc-index pc ell pos i 0 0))
         (entry (s14-reset-layer-entry pos ell rom tape))
         (row (s14-reached-swiglu-row i ell pos entry rom tape)))
    (implies (and (natp off) (< off 9) (natp i) (natp pos))
      (equal (m5d-computational-prefix-at-site pc ix ell pos rom tape)
             (s14-swiglu-prefix off i row rom tape))))
  :hints (("Goal"
    :use (m5d-scalar-swiglu-site-shape
          (:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
            (pc (+ 75 off)) (index (m5d-pc-index (+ 75 off) ell pos i 0 0))
            (rom (stories260k-fixed-rom)))
          (:instance s14-reference-span-split
            (n (* 9 i)) (m off) (i 0) (block (s14-swiglu-block ell pos))
            (ram (s14-m1-layer-state 38 ell pos
                   (s14-reset-layer-entry pos ell (stories260k-fixed-rom) tape)
                   (stories260k-fixed-rom) tape))
            (rom (stories260k-fixed-rom)))
          (:instance s14-real-swiglu-span-equals-its-clock-ordered-operations
            (n off)
            (ram (s14-reached-swiglu-row i ell pos
                   (s14-reset-layer-entry pos ell (stories260k-fixed-rom) tape)
                   (stories260k-fixed-rom) tape))
            (rom (stories260k-fixed-rom))))
    :in-theory (e/d (s14-reached-swiglu-row s14-m1-layer-state)
                    (m5d-layout take m5d-pc-index))
    :do-not-induct t))))

(local
 (defthmd m5d-swiglu-magnitude-and-exponential-fit
  (implies (and (signed-byte-p 16 gate) (s14-probability-p e))
    (and (signed-byte-p 64 (abs gate)) (signed-byte-p 32 e)))
  :hints (("Goal" :in-theory (enable signed-byte-p integer-range-p
                                       s14-probability-p s14-integer-between)))))

(local
 (defthmd m5d-swiglu-row-scalar-transaction-fits-from-bounded-gate-and-up
  (let* ((rom (stories260k-fixed-rom))
         (g (tp-read (list :gate i) row rom tape))
         (u (tp-read (list :up i) row rom tape))
         (decoded (m5d-literal-site-decode (+ 75 off) i 0 0 ell pos))
         (ram (s14-swiglu-prefix off i row rom tape)))
    (implies (and (natp off) (< off 9) (natp i) (signed-byte-p 16 g) (signed-byte-p 16 u))
      (m5d-original-scalar-transaction-fits (tp-transaction decoded ram rom tape))))
  :hints (("Goal"
    :cases ((equal off 0) (equal off 1) (equal off 2) (equal off 3) (equal off 4)
            (equal off 5) (equal off 6) (equal off 7) (equal off 8))
    :use ((:instance s14-swiglu-abs-selects-an-admissible-trained-probability
            (g (tp-read (list :gate i) row (stories260k-fixed-rom) tape)) (ram row))
          (:instance m5d-swiglu-magnitude-and-exponential-fit
            (gate (tp-read (list :gate i) row (stories260k-fixed-rom) tape))
            (e (s14-swiglu-exp (tp-read (list :gate i) row (stories260k-fixed-rom) tape)
                 row (stories260k-fixed-rom) tape)))
          (:instance s14-m1-swiglu-products-and-positive-divisor-fit
            (gate (tp-read (list :gate i) row (stories260k-fixed-rom) tape))
            (up (tp-read (list :up i) row (stories260k-fixed-rom) tape))
            (e (s14-swiglu-exp (tp-read (list :gate i) row (stories260k-fixed-rom) tape)
                 row (stories260k-fixed-rom) tape)))
          (:instance m5d-original-div-result-fits-signed64
            (numerator (s14-swiglu-num (tp-read (list :gate i) row (stories260k-fixed-rom) tape)
                         (tp-read (list :up i) row (stories260k-fixed-rom) tape)
                         (s14-swiglu-exp (tp-read (list :gate i) row (stories260k-fixed-rom) tape)
                           row (stories260k-fixed-rom) tape)))
            (denom (s14-swiglu-den
                     (s14-swiglu-exp (tp-read (list :gate i) row (stories260k-fixed-rom) tape)
                       row (stories260k-fixed-rom) tape)))))
    :expand ((s14-swiglu-prefix 0 i row (stories260k-fixed-rom) tape)
             (s14-swiglu-prefix 1 i row (stories260k-fixed-rom) tape)
             (s14-swiglu-prefix 2 i row (stories260k-fixed-rom) tape)
             (s14-swiglu-prefix 3 i row (stories260k-fixed-rom) tape)
             (s14-swiglu-prefix 4 i row (stories260k-fixed-rom) tape)
             (s14-swiglu-prefix 5 i row (stories260k-fixed-rom) tape)
             (s14-swiglu-prefix 6 i row (stories260k-fixed-rom) tape)
             (s14-swiglu-prefix 7 i row (stories260k-fixed-rom) tape)
             (s14-swiglu-prefix 8 i row (stories260k-fixed-rom) tape))
    :in-theory
      (e/d (m5d-original-scalar-transaction-fits m5d-original-scalar-arguments-fit
            m5d-original-scalar-value-fits m5d-original-scalar-width
            m5d-literal-site-decode m5d-loop-bindings m5d-source-block m5d-within-block m5d-layout
            m5d-local-blocks m5d-region-blocks m5d-source-region
            tp-layer tp-rms tp-project tp-rope tp-attend tp-block tp-transaction tp-args
            tp-address tp-index tp-indices tp-get tp-value s14-m1-op s14-swiglu-cell-step
            s14-swiglu-exp s14-swiglu-den s14-swiglu-num posp
            m5d-read-a-scalar-after-an-original-write m5d-original-tp-read-is-integer
            s14-read-an-indexed-bank-survives-different-bank-write s14-projection-read-fixed-weight
            signed-byte-p integer-range-p)
           (round floor mod tp-read tp-write))
    :do-not '(preprocess)
    :do-not-induct t))))

(defthmd m5d-fitted-swiglu-scalar-transactions-fit
  (implies (and (natp off) (< off 9)
                (m5d-live-coordinate-p (+ 75 off) age i j k ell pos limit))
    (m5d-original-scalar-transaction-fits
      (m5d-fitted-prefix-transaction (+ 75 off) i j k ell pos (stories260k-fixed-rom) tape)))
  :hints (("Goal"
    :use (m5d-scalar-swiglu-live-coordinates m5d-scalar-swiglu-site-is-a-prefix-of-the-actual-row
          (:instance m5d-live-prefix-transaction-is-the-literal-site-transaction
            (pc (+ 75 off)) (rom (stories260k-fixed-rom)))
          (:instance m5d-swiglu-row-scalar-transaction-fits-from-bounded-gate-and-up
            (row (s14-reached-swiglu-row i ell pos
                   (s14-reset-layer-entry pos ell (stories260k-fixed-rom) tape)
                   (stories260k-fixed-rom) tape)))
          (:instance s14-swiglu-reads-a16-for-every-row-and-leaves-w2-only-a16-inputs
            (ram (s14-reset-layer-entry pos ell (stories260k-fixed-rom) tape))
            (rom (stories260k-fixed-rom))))
    :in-theory (disable signed-byte-p m5d-pc-index s14-swiglu-prefix)
    :do-not-induct t)))
