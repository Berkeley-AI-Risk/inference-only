(in-package "ACL2")
(include-book "stage-47/reference-fitted-scalar-swiglu/reference-fitted-scalar-swiglu" :dir :fit14-model-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom)
  tp-layer tp-attend tp-rope tp-project tp-head tp-position tp-rms tp-get tp-read tp-write
  tp-run-plan tp-run-block tp-decode tp-transaction tp-value s14-m1-op
  s14-reference-span s14-reference-span-is-the-m1-block-suffix
  s14-reset-layer-entry s14-reached-swiglu-row s14-swiglu-block s14-swiglu-prefix s14-swiglu-exp-is-independent-of-scratch
  m5d-computational-prefix-at-site m5d-live-coordinate-p m5d-hardware-coordinate-p
  m5d-source-block m5d-fitted-prefix-transaction m5d-layout (tau-system))))
; The local row layout and prefix lemmas follow the released
; reference-fitted-scalar-swiglu numerical book.
(local
 (defthmd s260-scalar-swiglu-site-shape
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
 (defthm s260-scalar-swiglu-live-coordinates
  (implies (and (natp off) (< off 9)
                (m5d-live-coordinate-p (+ 75 off) age i j k ell pos limit))
    (and (natp i) (< i 172) (equal j 0) (equal k 0) (natp ell) (natp pos)))
  :rule-classes nil
  :hints (("Goal" :use (s260-scalar-swiglu-site-shape)
    :in-theory (e/d (m5d-live-coordinate-p m5d-hardware-coordinate-p m5d-pc-dim)
                   (m5d-pc-slot))
    :do-not-induct t))))

(local
 (defthmd s260-scalar-swiglu-site-is-a-prefix-of-the-actual-row
  (let* ((rom (stories260k-fixed-rom))
         (pc (+ 75 off))
         (ix (m5d-pc-index pc ell pos i 0 0))
         (entry (s14-reset-layer-entry pos ell rom tape))
         (row (s14-reached-swiglu-row i ell pos entry rom tape)))
    (implies (and (natp off) (< off 9) (natp i) (natp pos))
      (equal (m5d-computational-prefix-at-site pc ix ell pos rom tape)
             (s14-swiglu-prefix off i row rom tape))))
  :hints (("Goal"
    :use (s260-scalar-swiglu-site-shape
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

(defthmd s260-the-first-eight-swiglu-row-clocks-preserve-the-gate-and-up-words
 (implies (and (natp off) (< off 9))
  (let ((ending (s14-swiglu-prefix off i ram rom tape)))
   (and (equal (tp-read (list :gate i) ending rom tape) (tp-read (list :gate i) ram rom tape))
        (equal (tp-read (list :up i) ending rom tape) (tp-read (list :up i) ram rom tape)))))
 :hints (("Goal" :induct (s14-swiglu-prefix off i ram rom tape)
    :in-theory (e/d (s14-swiglu-prefix) (tp-read tp-write s14-swiglu-cell-step)))
   ("Subgoal *1/2" :cases ((equal off 1) (equal off 2) (equal off 3) (equal off 4) (equal off 5) (equal off 6) (equal off 7) (equal off 8))
    :in-theory (e/d (s14-swiglu-prefix s14-swiglu-cell-step s14-read-an-indexed-bank-survives-different-bank-write) (tp-read tp-write s14-m1-op)) :do-not-induct t)))
(defthmd s260-a-reached-swiglu-row-reads-signed-sixteen-bit-gate-and-up-coordinates
 (let* ((pc (+ 75 off)) (rom (stories260k-fixed-rom))
        (ram (m5d-computational-prefix-at-site pc (m5d-pc-index pc ell pos i j k) ell pos rom tape)))
  (implies (and (natp off) (< off 9) (m5d-live-coordinate-p pc age i j k ell pos limit))
     (and (natp i) (signed-byte-p 16 (tp-read (list :gate i) ram rom tape))
                   (signed-byte-p 16 (tp-read (list :up i) ram rom tape)))))
 :hints (("Goal" :use (s260-scalar-swiglu-live-coordinates s260-scalar-swiglu-site-is-a-prefix-of-the-actual-row
        (:instance s260-the-first-eight-swiglu-row-clocks-preserve-the-gate-and-up-words
          (ram (s14-reached-swiglu-row i ell pos (s14-reset-layer-entry pos ell (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape))
          (rom (stories260k-fixed-rom)))
        (:instance s14-swiglu-reads-a16-for-every-row-and-leaves-w2-only-a16-inputs
          (ram (s14-reset-layer-entry pos ell (stories260k-fixed-rom) tape)) (rom (stories260k-fixed-rom))))
    :in-theory (disable signed-byte-p m5d-pc-index s14-swiglu-prefix) :do-not-induct t)))
