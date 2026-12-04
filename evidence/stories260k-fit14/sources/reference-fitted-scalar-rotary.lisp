; Original query and key rotary scalar reads and retirements, PCs 22–37.
(in-package "ACL2")

(include-book "reference-fitted-scalar-contract" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom)
  tp-layer tp-attend tp-rope tp-project tp-head tp-position tp-rms tp-get tp-read tp-write
  tp-run-plan tp-run-block tp-decode tp-transaction tp-value s14-m1-op
  s14-reference-span s14-reference-span-is-the-m1-block-suffix s14-rotary-row-entry
  s14-rope-pair-prefix s14-reset-layer-entry s14-m1-layer-state
  m5d-computational-prefix-at-site m5d-live-coordinate-p m5d-hardware-coordinate-p
  m5d-source-block m5d-fitted-prefix-transaction m5d-literal-site-decode m5d-layout (tau-system))))

(local
 (defund m5d-scalar-rope-pc (src off)
  (+ (if (equal src :q) 22 30) off)))

(local
 (defthmd m5d-rotary-scalar-site-layout
  (let ((pc (m5d-scalar-rope-pc src off)))
    (implies (and (member-eq src '(:q :k)) (natp off) (< off 8))
      (and (equal (m5d-source-block pc ell pos)
                  (car (tp-rope src (s14-rope-pair-count src) ell pos)))
           (equal (m5d-pc-index pc ell pos i 0 0) (+ (* 8 i) off))
           (equal (take (car (m5d-layout pc)) (m5d-region-blocks pc ell pos))
                  (take (s14-rope-start-block src) (tp-layer ell pos))))))
  :hints (("Goal"
    :cases ((equal off 0) (equal off 1) (equal off 2) (equal off 3)
            (equal off 4) (equal off 5) (equal off 6) (equal off 7))
    :in-theory (enable m5d-scalar-rope-pc s14-rope-start-block s14-rope-pair-count
                       m5d-pc-index m5d-flat-index m5d-pc-dim m5d-source-block
                       m5d-within-block m5d-body-width m5d-layout m5d-local-blocks
                       m5d-region-blocks m5d-source-region tp-layer tp-rms tp-project
                       tp-rope tp-attend tp-block nth nthcdr)
    :do-not-induct t))))

(local
 (defthm m5d-rotary-scalar-live-coordinates
  (implies (and (member-eq src '(:q :k)) (natp off) (< off 8)
                (m5d-live-coordinate-p (m5d-scalar-rope-pc src off) age i j k ell pos limit))
    (and (natp i) (< i (s14-rope-pair-count src)) (equal j 0) (equal k 0)
         (natp ell) (natp pos)))
  :rule-classes nil
  :hints (("Goal" :use (m5d-rotary-scalar-site-layout)
    :in-theory (e/d (m5d-live-coordinate-p m5d-hardware-coordinate-p m5d-pc-dim
                     m5d-scalar-rope-pc tp-rope tp-block)
                    (m5d-pc-slot))
    :do-not-induct t))))

(local
 (defthmd m5d-rotary-scalar-site-is-the-reached-row-prefix
  (let* ((rom (stories260k-fixed-rom))
         (pc (m5d-scalar-rope-pc src off))
         (entry (s14-reset-layer-entry pos ell rom tape))
         (row (s14-rotary-row-entry src i ell pos entry rom tape)))
    (implies (and (member-eq src '(:q :k)) (natp off) (< off 8) (natp i) (natp pos))
      (equal (m5d-computational-prefix-at-site pc (m5d-pc-index pc ell pos i 0 0) ell pos rom tape)
             (s14-rope-pair-prefix off src i pos row rom tape))))
  :hints (("Goal"
    :use (m5d-rotary-scalar-site-layout
          (:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
            (pc (m5d-scalar-rope-pc src off)) (index (m5d-pc-index (m5d-scalar-rope-pc src off) ell pos i 0 0))
            (rom (stories260k-fixed-rom)))
          (:instance s14-reference-span-split
            (n (* 8 i)) (m off) (i 0)
            (block (car (tp-rope src (s14-rope-pair-count src) ell pos)))
            (ram (s14-m1-layer-state (s14-rope-start-block src) ell pos
                   (s14-reset-layer-entry pos ell (stories260k-fixed-rom) tape)
                   (stories260k-fixed-rom) tape))
            (rom (stories260k-fixed-rom)))
          (:instance s14-rope-pair-prefix-is-the-actual-m1-order
            (n off) (pairs (s14-rope-pair-count src))
            (ram (s14-rotary-row-entry src i ell pos
                   (s14-reset-layer-entry pos ell (stories260k-fixed-rom) tape)
                   (stories260k-fixed-rom) tape))
            (rom (stories260k-fixed-rom))))
    :in-theory (e/d (m5d-scalar-rope-pc s14-rotary-row-entry s14-m1-layer-state)
                    (m5d-pc-index m5d-layout take s14-rope-start-block s14-rope-pair-count))
    :do-not-induct t))))

(local
 (defthmd m5d-rotary-rom-coordinate-ignores-scratch
  (equal (tp-read (list :rom which 0 pos (mod i 4)) ram rom tape)
         (s14-rotary-word which pos i rom))
  :hints (("Goal" :in-theory (enable s14-rotary-word tp-read)))))

(local
 (defthmd m5d-rotary-divide-by-16384-preserves-signed64
  (implies (signed-byte-p 33 raw) (signed-byte-p 64 (s14-m1-op :div raw 16384 0)))
  :hints (("Goal" :use ((:instance m5d-original-div-result-fits-signed64 (numerator raw) (denom 16384)))
    :in-theory (enable signed-byte-p integer-range-p)))))

(local
 (defthmd m5d-rotary-row-scalar-transaction-fits-from-pair-and-coefficients
  (let* ((rom (stories260k-fixed-rom))
         (x (tp-read (list src (* 2 i)) row rom tape))
         (y (tp-read (list src (+ 1 (* 2 i))) row rom tape))
         (cosine (s14-rotary-word :cos pos i rom))
         (sine (s14-rotary-word :sin pos i rom))
         (dec (m5d-literal-site-decode (m5d-scalar-rope-pc src off) i 0 0 ell pos))
         (ram (s14-rope-pair-prefix off src i pos row rom tape)))
    (implies (and (member-eq src '(:q :k)) (natp off) (< off 8) (natp i) (natp pos)
                  (signed-byte-p 16 x) (signed-byte-p 16 y)
                  (signed-byte-p 16 cosine) (signed-byte-p 16 sine))
      (m5d-original-scalar-transaction-fits (tp-transaction dec ram rom tape))))
  :hints (("Goal"
    :cases ((equal off 0) (equal off 1) (equal off 2) (equal off 3)
            (equal off 4) (equal off 5) (equal off 6) (equal off 7))
    :use ((:instance s14-m1-gain-and-rotary-products-fit
            (gain 0) (cosine (s14-rotary-word :cos pos i (stories260k-fixed-rom)))
            (sine (s14-rotary-word :sin pos i (stories260k-fixed-rom)))
            (x (tp-read (list src (* 2 i)) row (stories260k-fixed-rom) tape))
            (y (tp-read (list src (+ 1 (* 2 i))) row (stories260k-fixed-rom) tape)))
          (:instance m5d-rotary-divide-by-16384-preserves-signed64
            (raw (car (s14-rope-combinations
                   (tp-read (list src (* 2 i)) row (stories260k-fixed-rom) tape)
                   (tp-read (list src (+ 1 (* 2 i))) row (stories260k-fixed-rom) tape)
                   (s14-rotary-word :cos pos i (stories260k-fixed-rom))
                   (s14-rotary-word :sin pos i (stories260k-fixed-rom))))))
          (:instance m5d-rotary-divide-by-16384-preserves-signed64
            (raw (cadr (s14-rope-combinations
                   (tp-read (list src (* 2 i)) row (stories260k-fixed-rom) tape)
                   (tp-read (list src (+ 1 (* 2 i))) row (stories260k-fixed-rom) tape)
                   (s14-rotary-word :cos pos i (stories260k-fixed-rom))
                   (s14-rotary-word :sin pos i (stories260k-fixed-rom)))))))
    :expand ((s14-rope-pair-prefix 0 src i pos row (stories260k-fixed-rom) tape)
             (s14-rope-pair-prefix 1 src i pos row (stories260k-fixed-rom) tape)
             (s14-rope-pair-prefix 2 src i pos row (stories260k-fixed-rom) tape)
             (s14-rope-pair-prefix 3 src i pos row (stories260k-fixed-rom) tape)
             (s14-rope-pair-prefix 4 src i pos row (stories260k-fixed-rom) tape)
             (s14-rope-pair-prefix 5 src i pos row (stories260k-fixed-rom) tape)
             (s14-rope-pair-prefix 6 src i pos row (stories260k-fixed-rom) tape)
             (s14-rope-pair-prefix 7 src i pos row (stories260k-fixed-rom) tape))
    :in-theory (e/d (m5d-original-scalar-transaction-fits m5d-original-scalar-arguments-fit
                     m5d-original-scalar-value-fits m5d-original-scalar-width m5d-scalar-rope-pc
                     m5d-literal-site-decode m5d-loop-bindings m5d-source-block m5d-within-block
                     m5d-layout m5d-local-blocks m5d-region-blocks m5d-source-region
                     tp-layer tp-rms tp-project tp-rope tp-attend tp-block tp-transaction tp-args
                     tp-address tp-index tp-indices tp-get tp-value s14-m1-op s14-rope-step
                     s14-rope-combinations m5d-rotary-rom-coordinate-ignores-scratch
                     m5d-read-a-scalar-after-an-original-write m5d-original-tp-read-is-integer
                     s14-read-an-indexed-bank-survives-different-bank-write signed-byte-p integer-range-p)
                    (s14-rotary-word round floor mod tp-read tp-write))
    :do-not-induct t))))

(defthmd m5d-fitted-rotary-scalar-transactions-fit
  (let ((rom (stories260k-fixed-rom)))
    (implies (and (natp pc) (<= 22 pc) (< pc 38)
                  (m5d-live-coordinate-p pc age i j k ell pos limit))
      (m5d-original-scalar-transaction-fits (m5d-fitted-prefix-transaction pc i j k ell pos rom tape))))
  :hints (("Goal"
    :use ((:instance m5d-rotary-scalar-live-coordinates
            (src (if (< pc 30) :q :k)) (off (- pc (if (< pc 30) 22 30))))
          (:instance m5d-rotary-scalar-site-is-the-reached-row-prefix
            (src (if (< pc 30) :q :k)) (off (- pc (if (< pc 30) 22 30))))
          (:instance m5d-live-prefix-transaction-is-the-literal-site-transaction (rom (stories260k-fixed-rom)))
          (:instance m5d-rotary-row-scalar-transaction-fits-from-pair-and-coefficients
            (src (if (< pc 30) :q :k)) (off (- pc (if (< pc 30) 22 30)))
            (row (s14-rotary-row-entry (if (< pc 30) :q :k) i ell pos
                   (s14-reset-layer-entry pos ell (stories260k-fixed-rom) tape)
                   (stories260k-fixed-rom) tape)))
          (:instance s14-reached-rotary-row-reads-the-two-a16-projection-values
            (src (if (< pc 30) :q :k)) (ram (s14-reset-layer-entry pos ell (stories260k-fixed-rom) tape))
            (rom (stories260k-fixed-rom)))
          s14-trained-rotary-reads-fit-signed16)
    :in-theory (e/d (m5d-scalar-rope-pc) (s14-rotary-word m5d-pc-index signed-byte-p))
    :do-not-induct t)))
