; Original scalar DIV/SAT pairs at the seven layer projection exits.
(in-package "ACL2")

(include-book "reference-fitted-scalar-contract" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom)
  tp-layer tp-attend tp-rope tp-project tp-head tp-position tp-rms tp-get tp-read tp-write
  tp-run-plan tp-run-block tp-decode tp-transaction tp-value s14-m1-op
  s14-reference-span s14-reference-span-is-the-m1-block-suffix s14-projection-entry
  s14-reset-layer-entry s14-m1-layer-state s14-stage-projection s14-stage-project-plan
  m5d-computational-prefix-at-site m5d-live-coordinate-p m5d-hardware-coordinate-p
  m5d-source-block m5d-fitted-prefix-transaction m5d-layout (tau-system))))

(local
 (defund m5d-scalar-projection-kind (pc)
   (case pc
     ((12 13) :wq) ((16 17) :wk) ((20 21) :wv) ((55 56) :wo)
     ((69 70) :w1) ((73 74) :w3) ((86 87) :w2) (otherwise nil))))

(local
 (defthmd m5d-scalar-projection-layout
  (let* ((w (m5d-scalar-projection-kind pc))
         (stage (s14-stage-projection w))
         (p (s14-stage-project-plan w ell pos))
         (off (m5d-within-block pc)))
    (implies w
      (and (natp pc) (<= 12 pc) (< pc 90) stage (natp off) (< off 2)
           (equal (m5d-pc-dim pc ell pos 0) (nth 1 stage))
           (equal (m5d-pc-dim pc ell pos 1) 1)
           (equal (m5d-pc-dim pc ell pos 2) 1)
           (equal (m5d-source-block pc ell pos) (caddr p))
           (equal (m5d-pc-index pc ell pos i 0 0) (+ (* 2 i) off))
           (equal (take (car (m5d-layout pc)) (m5d-region-blocks pc ell pos))
                  (append (take (car stage) (tp-layer ell pos)) (take 2 p))))))
  :hints (("Goal"
    :cases ((equal pc 12) (equal pc 13) (equal pc 16) (equal pc 17)
            (equal pc 20) (equal pc 21) (equal pc 55) (equal pc 56)
            (equal pc 69) (equal pc 70) (equal pc 73) (equal pc 74)
            (equal pc 86) (equal pc 87))
    :in-theory (enable m5d-scalar-projection-kind s14-stage-projection s14-stage-project-plan
                       m5d-source-block m5d-pc-index m5d-flat-index m5d-pc-dim m5d-body-width
                       m5d-within-block m5d-layout m5d-local-blocks m5d-region-blocks
                       m5d-source-region tp-layer tp-rms tp-project tp-rope tp-attend tp-block
                       nth nthcdr take)
    :do-not-induct t))))

(local
 (defthm m5d-scalar-projection-coordinates
  (let ((w (m5d-scalar-projection-kind pc)))
    (implies (and w (m5d-live-coordinate-p pc age i j k ell pos limit))
      (and (natp i) (< i (nth 1 (s14-stage-projection w))) (equal j 0) (equal k 0)
           (natp ell) (< ell 5) (natp pos) (< pos 128))))
  :rule-classes nil
  :hints (("Goal" :use (m5d-scalar-projection-layout)
    :in-theory (e/d (m5d-live-coordinate-p m5d-hardware-coordinate-p)
                    (m5d-pc-slot m5d-pc-dim))
    :do-not-induct t))))

(local
 (defthmd m5d-scalar-projection-prefix-starts-after-the-trained-dot-products
  (let* ((rom (stories260k-fixed-rom))
         (w (m5d-scalar-projection-kind pc))
         (p (s14-stage-project-plan w ell pos))
         (after-dots (tp-run-plan (take 2 p) (s14-projection-entry w ell pos tape) rom tape)))
    (implies (and w (natp pos))
      (equal (m5d-computational-prefix-at-site pc index ell pos rom tape)
             (s14-reference-span index 0 (caddr p) after-dots rom tape))))
  :hints (("Goal"
    :use (m5d-scalar-projection-layout
          (:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
            (rom (stories260k-fixed-rom))))
    :in-theory (e/d (s14-projection-entry s14-m1-layer-state m5d-run-plan-append)
                    (m5d-layout take m5d-region-blocks m5d-pc-index m5d-within-block))
    :do-not-induct t))))

(local
 (defthmd m5d-remaining-projection-dot-still-fits-before-the-original-divide
  (let* ((rom (stories260k-fixed-rom))
         (s (s14-stage-projection w))
         (p (s14-stage-project-plan w ell pos))
         (entry (s14-projection-entry w ell pos tape))
         (after-dots (tp-run-plan (take 2 p) entry rom tape))
         (row (s14-reference-span (* 2 i) 0 (caddr p) after-dots rom tape)))
    (implies (and s (natp i) (< i (nth 1 s)) (natp pos) (< pos 128) (natp ell) (< ell 5))
      (signed-byte-p 33 (tp-read (list (nth 5 s) i) row rom tape))))
  :hints (("Goal"
    :use (s14-seven-stage-projections-have-all-reference-parameters
          (:instance s14-every-trained-projection-from-reset-has-a-signed33-dot-and-a16-write (q i))
          (:instance s14-real-clear-and-mac-blocks-equal-zero-seeded-dot
            (q i) (src (nth 4 (s14-stage-projection w))) (dst (nth 5 (s14-stage-projection w)))
            (rows (nth 1 (s14-stage-projection w))) (cols (nth 2 (s14-stage-projection w)))
            (div (nth 3 (s14-stage-projection w))) (ram (s14-projection-entry w ell pos tape))
            (rom (stories260k-fixed-rom)))
          (:instance s14-quantization-block-normalizes-every-coordinate
            (n i) (r 0) (q i) (src (nth 4 (s14-stage-projection w))) (dst (nth 5 (s14-stage-projection w)))
            (rows (nth 1 (s14-stage-projection w))) (cols (nth 2 (s14-stage-projection w)))
            (div (nth 3 (s14-stage-projection w))) (rom (stories260k-fixed-rom))
            (ram (tp-run-plan (take 2 (s14-stage-project-plan w ell pos))
                   (s14-projection-entry w ell pos tape) (stories260k-fixed-rom) tape))))
    :in-theory (e/d (s14-stage-project-plan) (signed-byte-p s14-dot-scan s14-project-terms take))
    :do-not-induct t))))

(local
 (defthmd m5d-two-projection-row-scalar-transactions-fit
  (let* ((p (tp-project w src dst rows cols div ell pos))
         (block (caddr p))
         (ram (s14-reference-span off (* 2 i) block row rom tape))
         (tx (tp-transaction (tp-decode block (+ (* 2 i) off)) ram rom tape)))
    (implies (and (natp off) (< off 2) (natp i) (integerp div)
                  (not (member-eq dst '(:rom :tape)))
                  (signed-byte-p 33 (tp-read (list dst i) row rom tape)))
      (m5d-original-scalar-transaction-fits tx)))
  :hints (("Goal"
    :cases ((equal off 0) (equal off 1))
    :use ((:instance s14-row-major-digits (r i) (cols 2) (j 0))
          (:instance s14-row-major-digits (r i) (cols 2) (j 1))
          (:instance m5d-original-div-result-fits-signed64
            (numerator (tp-read (list dst i) row rom tape)) (denom div))
          (:instance m5d-signed-small-range-implies-signed64 (x (tp-read (list dst i) row rom tape))))
    :expand ((:free (idx bl st) (s14-reference-span 1 idx bl st rom tape))
             (:free (idx bl st) (s14-reference-span 0 idx bl st rom tape)))
    :in-theory (e/d (m5d-original-scalar-transaction-fits m5d-original-scalar-arguments-fit
                     m5d-original-scalar-value-fits m5d-original-scalar-width
                     tp-project tp-block tp-decode tp-loop-env tp-product tp-transaction
                     tp-address tp-args tp-index tp-indices tp-get tp-value s14-m1-op
                     m5d-read-a-scalar-after-an-original-write m5d-original-tp-read-is-integer)
                    (round floor mod signed-byte-p))
    :do-not-induct t))))

(defthmd m5d-fitted-projection-scalar-transactions-fit
  (implies (and (member-equal pc '(12 13 16 17 20 21 55 56 69 70 73 74 86 87))
                (m5d-live-coordinate-p pc age i j k ell pos limit))
    (m5d-original-scalar-transaction-fits
      (m5d-fitted-prefix-transaction pc i j k ell pos (stories260k-fixed-rom) tape)))
  :hints (("Goal"
    :use (m5d-scalar-projection-layout m5d-scalar-projection-coordinates
          (:instance m5d-scalar-projection-prefix-starts-after-the-trained-dot-products
            (index (m5d-pc-index pc ell pos i j k)))
          (:instance s14-seven-stage-projections-have-all-reference-parameters (w (m5d-scalar-projection-kind pc)))
          (:instance m5d-remaining-projection-dot-still-fits-before-the-original-divide (w (m5d-scalar-projection-kind pc)))
          (:instance s14-reference-span-split
            (n (* 2 i)) (m (m5d-within-block pc)) (i 0)
            (block (caddr (s14-stage-project-plan (m5d-scalar-projection-kind pc) ell pos)))
            (rom (stories260k-fixed-rom))
            (ram (tp-run-plan (take 2 (s14-stage-project-plan (m5d-scalar-projection-kind pc) ell pos))
                   (s14-projection-entry (m5d-scalar-projection-kind pc) ell pos tape)
                   (stories260k-fixed-rom) tape)))
          (:instance m5d-two-projection-row-scalar-transactions-fit
            (w (m5d-scalar-projection-kind pc)) (off (m5d-within-block pc))
            (src (nth 4 (s14-stage-projection (m5d-scalar-projection-kind pc))))
            (dst (nth 5 (s14-stage-projection (m5d-scalar-projection-kind pc))))
            (rows (nth 1 (s14-stage-projection (m5d-scalar-projection-kind pc))))
            (cols (nth 2 (s14-stage-projection (m5d-scalar-projection-kind pc))))
            (div (nth 3 (s14-stage-projection (m5d-scalar-projection-kind pc))))
            (rom (stories260k-fixed-rom))
            (row (s14-reference-span (* 2 i) 0
                   (caddr (s14-stage-project-plan (m5d-scalar-projection-kind pc) ell pos))
                   (tp-run-plan (take 2 (s14-stage-project-plan (m5d-scalar-projection-kind pc) ell pos))
                     (s14-projection-entry (m5d-scalar-projection-kind pc) ell pos tape)
                     (stories260k-fixed-rom) tape)
                   (stories260k-fixed-rom) tape))))
    :in-theory (e/d (m5d-fitted-prefix-transaction m5d-scalar-projection-kind s14-stage-project-plan)
                    (m5d-within-block m5d-pc-index signed-byte-p take))
    :do-not-induct t)))
