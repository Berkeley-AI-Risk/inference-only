(in-package "ACL2")

(include-book "stage-47/reference-fitted-scalar-projection/reference-fitted-scalar-projection" :dir :fit14-model-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "stage-09/reference-fitted-attention-divisor/reference-fitted-attention-divisor" :dir :fit14-model-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; The projection layout, prefix decomposition and unread-row argument follow
; the released reference-fitted-scalar-projection numerical proof. Keep the
; dot product before division and expose its width as the numerator bound.
(encapsulate ()
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom)
  tp-layer tp-attend tp-rope tp-project tp-head tp-position tp-rms tp-get tp-read tp-write
  tp-run-plan tp-run-block tp-decode tp-transaction tp-value s14-m1-op
  s14-reference-span s14-reference-span-is-the-m1-block-suffix s14-projection-entry
  s14-reset-layer-entry s14-m1-layer-state s14-stage-projection s14-stage-project-plan
  m5d-computational-prefix-at-site m5d-live-coordinate-p m5d-hardware-coordinate-p
  m5d-source-block m5d-fitted-prefix-transaction m5d-layout (tau-system))))

(defund s260-projection-exit-weight (pc)
   (case pc
     (12 :wq) (16 :wk) (20 :wv) (55 :wo)
     (69 :w1) (73 :w3) (86 :w2) (otherwise nil)))

(local
 (defthmd s260-projection-exit-layout
  (let* ((w (s260-projection-exit-weight pc))
         (stage (s14-stage-projection w))
         (p (s14-stage-project-plan w ell pos))
         (off (m5d-within-block pc)))
    (implies w
      (and (natp pc) (<= 12 pc) (< pc 90) stage (equal off 0)
           (equal (m5d-pc-dim pc ell pos 0) (nth 1 stage))
           (equal (m5d-pc-dim pc ell pos 1) 1)
           (equal (m5d-pc-dim pc ell pos 2) 1)
           (equal (m5d-source-block pc ell pos) (caddr p))
           (equal (m5d-pc-index pc ell pos i 0 0) (* 2 i))
           (equal (take (car (m5d-layout pc)) (m5d-region-blocks pc ell pos))
                  (append (take (car stage) (tp-layer ell pos)) (take 2 p))))))
  :hints (("Goal"
    :cases ((equal pc 12)  (equal pc 16)
            (equal pc 20)  (equal pc 55)
            (equal pc 69)  (equal pc 73)
            (equal pc 86))
    :in-theory (enable s260-projection-exit-weight s14-stage-projection s14-stage-project-plan
                       m5d-source-block m5d-pc-index m5d-flat-index m5d-pc-dim m5d-body-width
                       m5d-within-block m5d-layout m5d-local-blocks m5d-region-blocks
                       m5d-source-region tp-layer tp-rms tp-project tp-rope tp-attend tp-block
                       nth nthcdr take)
    :do-not-induct t))))

(local
 (defthm s260-projection-exit-coordinates
  (let ((w (s260-projection-exit-weight pc)))
    (implies (and w (m5d-live-coordinate-p pc age i j k ell pos limit))
      (and (natp i) (< i (nth 1 (s14-stage-projection w))) (equal j 0) (equal k 0)
           (natp ell) (< ell 5) (natp pos) (< pos 128))))
  :rule-classes nil
  :hints (("Goal" :use (s260-projection-exit-layout)
    :in-theory (e/d (m5d-live-coordinate-p m5d-hardware-coordinate-p)
                    (m5d-pc-slot m5d-pc-dim))
    :do-not-induct t))))

(local
 (defthmd s260-projection-exit-begins-after-the-trained-dot-products
  (let* ((rom (stories260k-fixed-rom))
         (w (s260-projection-exit-weight pc))
         (p (s14-stage-project-plan w ell pos))
         (after-dots (tp-run-plan (take 2 p) (s14-projection-entry w ell pos tape) rom tape)))
    (implies (and w (natp pos))
      (equal (m5d-computational-prefix-at-site pc index ell pos rom tape)
             (s14-reference-span index 0 (caddr p) after-dots rom tape))))
  :hints (("Goal"
    :use (s260-projection-exit-layout
          (:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
            (rom (stories260k-fixed-rom))))
    :in-theory (e/d (s14-projection-entry s14-m1-layer-state m5d-run-plan-append)
                    (m5d-layout take m5d-region-blocks m5d-pc-index m5d-within-block))
    :do-not-induct t))))

(local
 (defthmd s260-unread-row-retains-its-trained-dot-product-width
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


(defthmd s260-the-numerator-before-every-trained-projection-division-fits-signed33
 (let* ((weight (s260-projection-exit-weight pc))
        (rom (stories260k-fixed-rom))
        (ram (m5d-computational-prefix-at-site pc (m5d-pc-index pc ell pos i j k) ell pos rom tape))
        (dst (nth 5 (s14-stage-projection weight))))
   (implies (and weight (m5d-live-coordinate-p pc age i j k ell pos limit))
            (signed-byte-p 33 (tp-read (list dst i) ram rom tape))))
 :hints (("Goal"
   :use (s260-projection-exit-layout s260-projection-exit-coordinates
         (:instance s260-projection-exit-begins-after-the-trained-dot-products (index (m5d-pc-index pc ell pos i j k)))
         (:instance s260-unread-row-retains-its-trained-dot-product-width (w (s260-projection-exit-weight pc))))
   :in-theory (union-theories '((:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
)

(defthm s260-attention-division-index-is-the-current-coordinate
 (implies (m5d-live-coordinate-p 52 age i j k ell pos limit)
    (and (natp pos) (< pos 128) (natp ell) (< ell 5) (natp i) (< i 64)
         (equal (m5d-pc-index 52 ell pos i j k) i)))
 :hints (("Goal" :in-theory (e/d (m5d-pc-index m5d-flat-index m5d-pc-dim m5d-body-width m5d-within-block m5d-layout
      m5d-source-block m5d-local-blocks m5d-region-blocks m5d-source-region m5d-live-coordinate-p m5d-hardware-coordinate-p
      tp-layer tp-project tp-rope tp-rms tp-head tp-position tp-attend tp-block nth nthcdr take) (m5d-pc-slot tp-plan)) :do-not-induct t)) :rule-classes nil)
(encapsulate ()
 (local (include-book "arithmetic-3/floor-mod/floor-mod" :dir :system))
(defthmd s260-attention-coordinate-selects-its-head-and-lane
 (implies (and (natp i) (< i 64)) (and (natp (floor i 8)) (< (floor i 8) 8)
       (natp (mod i 8)) (< (mod i 8) 8) (equal (+ (* 8 (floor i 8)) (mod i 8)) i)))
 :hints (("Goal" :use ((:instance floor-mod-elim-weak (x i) (y 8))) :in-theory (disable mod floor floor-mod-elim-weak)))))
(defthmd s260-the-numerator-before-attention-division-fits-signed56
 (b* ((rom (stories260k-fixed-rom)) (ram (m5d-computational-prefix-at-site 52 (m5d-pc-index 52 ell pos i j k) ell pos rom tape)))
  (implies (m5d-live-coordinate-p 52 age i j k ell pos limit) (signed-byte-p 56 (tp-read (list :att i) ram rom tape))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-attention-division-index-is-the-current-coordinate s260-attention-coordinate-selects-its-head-and-lane
      (:instance m5d-pc52-starts-at-the-proved-attention-division-prefix (index i) (rom (stories260k-fixed-rom)))
      (:instance s14-trained-attention-div-and-output-widths-from-reset-no-data-premises (h (floor i 8)) (k (mod i 8)))
      (:instance s14-quantizing-attention-changes-only-addressed-lanes (i 0) (n i) (q i)
           (ram (s14-attention-score-suffix-state 3 ell pos (s14-reached-probability-entry ell pos (stories260k-fixed-rom) tape) (stories260k-fixed-rom) tape))
           (rom (stories260k-fixed-rom))))
   :in-theory (union-theories '(m5d-attention-division-block (:e natp) commutativity-of-+ unicity-of-0 fix) (theory 'minimal-theory)))))
