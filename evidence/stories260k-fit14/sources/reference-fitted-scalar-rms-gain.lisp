; The four original RMS normalization instructions at each of its three sites.
(in-package "ACL2")

(include-book "reference-fitted-scalar-rms-setup" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom)
  tp-layer tp-attend tp-rope tp-project tp-head tp-position tp-rms tp-get tp-read tp-write
  tp-run-plan tp-run-block tp-decode tp-transaction tp-value s14-m1-op
  s14-reference-span s14-reference-span-is-the-m1-block-suffix s14-reached-rms-coordinate
  s14-reached-rms-entry m5d-computational-prefix-at-site m5d-live-coordinate-p
  m5d-hardware-coordinate-p m5d-source-block m5d-fitted-prefix-transaction m5d-layout (tau-system))))

(local
 (defund m5d-scalar-rms-normalize-site-p (pc)
   (member-equal pc '(6 7 8 9 63 64 65 66 94 95 96 97))))

(local
 (defund m5d-scalar-rms-normalize-slot (pc)
   (- pc (cond ((< pc 10) 6) ((< pc 67) 63) (t 94)))))

(local
 (defthmd m5d-scalar-rms-normalization-layout
  (let* ((gain (m5d-site-rms-gain (1- pc)))
         (plan (tp-rms gain :x 64 ell pos))
         (off (m5d-scalar-rms-normalize-slot pc)))
    (implies (and (m5d-scalar-rms-normalize-site-p pc)
                  (implies (<= 94 pc) (equal ell 0)))
      (and (natp pc) (<= 6 pc) (< pc 104)
           (equal (m5d-source-block pc ell pos) (cadddr plan))
           (equal (m5d-pc-index pc ell pos i 0 0) (+ (* 4 i) off))
           (natp off) (< off 4)
           (member-eq gain '(:an :fn :final))
           (equal (take (car (m5d-layout pc)) (m5d-region-blocks pc ell pos))
                  (append (m5d-site-rms-region-prefix (1- pc) ell pos) (take 3 plan))))))
  :hints (("Goal"
    :cases ((equal pc 6) (equal pc 7) (equal pc 8) (equal pc 9)
            (equal pc 63) (equal pc 64) (equal pc 65) (equal pc 66)
            (equal pc 94) (equal pc 95) (equal pc 96) (equal pc 97))
    :in-theory (enable m5d-scalar-rms-normalize-site-p m5d-scalar-rms-normalize-slot
                       m5d-site-rms-gain m5d-site-rms-region-prefix m5d-source-block
                       m5d-pc-index m5d-pc-dim m5d-flat-index m5d-within-block m5d-body-width
                       m5d-layout m5d-local-blocks m5d-region-blocks m5d-source-region
                       tp-layer tp-head tp-rms tp-project tp-rope tp-attend tp-block nth nthcdr take)
    :do-not-induct t))))

(local
 (defthm m5d-scalar-rms-normalization-coordinates
  (implies (and (m5d-scalar-rms-normalize-site-p pc)
                (m5d-live-coordinate-p pc age i j k ell pos limit))
    (and (natp i) (< i 64) (equal j 0) (equal k 0)
         (natp pos) (< pos 128) (natp ell) (implies (<= 94 pc) (equal ell 0))))
  :rule-classes nil
  :hints (("Goal" :use (m5d-scalar-rms-normalization-layout)
    :in-theory (e/d (m5d-scalar-rms-normalize-site-p m5d-live-coordinate-p
                     m5d-hardware-coordinate-p m5d-pc-dim tp-rms tp-block)
                    (m5d-pc-slot))
    :do-not-induct t))))

(local
 (defthmd m5d-scalar-rms-normalization-prefix-is-a-short-row-prefix
  (let* ((gain (m5d-site-rms-gain (1- pc)))
         (off (m5d-scalar-rms-normalize-slot pc))
         (rom (stories260k-fixed-rom))
         (bl (cadddr (tp-rms gain :x 64 ell pos))))
    (implies (and (m5d-scalar-rms-normalize-site-p pc) (natp pos) (natp i)
                  (implies (<= 94 pc) (equal ell 0)))
      (equal (m5d-computational-prefix-at-site pc (m5d-pc-index pc ell pos i 0 0) ell pos rom tape)
             (s14-reference-span off (* 4 i) bl
               (s14-reached-rms-coordinate gain i ell pos tape) rom tape))))
  :hints (("Goal"
    :cases ((< pc 10) (<= 94 pc))
    :use (m5d-scalar-rms-normalization-layout
          (:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
            (index (m5d-pc-index pc ell pos i 0 0)) (rom (stories260k-fixed-rom)))
          (:instance s14-reference-span-split
            (n (* 4 i)) (m (m5d-scalar-rms-normalize-slot pc)) (i 0)
            (block (cadddr (tp-rms (m5d-site-rms-gain (1- pc)) :x 64 ell pos)))
            (rom (stories260k-fixed-rom))
            (ram (tp-run-plan (take 3 (tp-rms (m5d-site-rms-gain (1- pc)) :x 64 ell pos))
                   (s14-reached-rms-entry (m5d-site-rms-gain (1- pc)) ell pos tape)
                   (stories260k-fixed-rom) tape))))
    :in-theory (e/d (m5d-scalar-rms-normalize-site-p m5d-site-rms-gain m5d-site-rms-region-prefix
                     s14-reached-rms-entry s14-m1-layer-state m5d-run-plan-append
                     s14-reached-rms-coordinate)
                    (m5d-pc-index m5d-layout m5d-region-blocks take s14-reset-layer-entry s14-run-token-prefix))
    :do-not-induct t))))

(local
 (defthmd m5d-original-gain-row-does-not-write-the-root
  (implies (natp index)
    (let* ((block (cadddr (tp-rms gain :x 64 ell pos)))
           (tx (tp-transaction (tp-decode block index) ram rom tape)))
      (not (equal (car (last (nth 2 tx))) :den))))
  :hints (("Goal"
    :cases ((equal (mod (nfix index) 4) 0) (equal (mod (nfix index) 4) 1)
            (equal (mod (nfix index) 4) 2) (equal (mod (nfix index) 4) 3))
    :in-theory (e/d (tp-rms tp-block tp-decode tp-product tp-transaction
                     tp-loop-env tp-address tp-index tp-indices tp-args)
                    (mod floor))
    :do-not-induct t))))

(local
 (defthmd m5d-original-gain-prefix-preserves-the-root-value
  (implies (natp index)
    (let ((block (cadddr (tp-rms gain :x 64 ell pos))))
      (equal (tp-read '(:den) (s14-reference-span n index block ram rom tape) rom tape)
             (tp-read '(:den) ram rom tape))))
  :hints (("Goal"
    :induct (s14-reference-span n index (cadddr (tp-rms gain :x 64 ell pos)) ram rom tape)
    :in-theory (enable s14-reference-span m5d-read-a-scalar-after-an-original-write))
    ("Subgoal *1/2" :use (m5d-original-gain-row-does-not-write-the-root)))))

(local
 (defthmd m5d-reached-gain-row-retains-the-original-root-width
  (let* ((rom (stories260k-fixed-rom))
         (row (s14-reached-rms-coordinate gain i ell pos tape)))
    (implies (and (member-eq gain '(:an :fn :final)) (natp ell) (natp pos) (< pos 128)
                  (natp i) (< i 64) (implies (equal gain :final) (equal ell 0)))
      (signed-byte-p 48 (tp-read '(:den) row rom tape))))
  :hints (("Goal"
    :use ((:instance m5d-original-gain-prefix-preserves-the-root-value
            (index 0) (n (* 4 i)) (rom (stories260k-fixed-rom))
            (ram (tp-run-plan (take 3 (tp-rms gain :x 64 ell pos))
                   (s14-reached-rms-entry gain ell pos tape) (stories260k-fixed-rom) tape)))
          (:instance s14-rms-den-read-from-arbitrary-initial-scratch
            (ram (s14-reached-rms-entry gain ell pos tape)) (rom (stories260k-fixed-rom)))
          (:instance s14-reached-rms-square-accumulator-radicand-and-gain-fit-for-all-three-rms-sites
            (q i))
          (:instance m5d-original-u45-radicand-root-fits-signed48
            (rad (s14-m1-op :mac 10737
                  (s14-rms-scan
                    (s14-rms-input-sequence 0 64 (s14-reached-rms-entry gain ell pos tape)
                      (stories260k-fixed-rom) tape) 0) 256))))
    :in-theory (e/d (s14-reached-rms-coordinate)
                    (signed-byte-p unsigned-byte-p s14-rms-scan s14-rms-input-sequence take))
    :do-not-induct t))))

(local
 (defthmd m5d-rms-gain-row-scalar-transaction-fits
  (let* ((x (tp-read (list :x i) row rom tape))
         (w (s14-rms-gained-word gain ell i row rom tape))
         (d (tp-read '(:den) row rom tape))
         (bl (cadddr (tp-rms gain :x 64 ell pos)))
         (ram (s14-reference-span off (* 4 i) bl row rom tape))
         (tx (tp-transaction (tp-decode bl (+ (* 4 i) off)) ram rom tape)))
    (implies (and (natp off) (< off 4) (natp i) (natp ell)
                  (signed-byte-p 16 x) (signed-byte-p 10 w) (signed-byte-p 48 d))
      (m5d-original-scalar-transaction-fits tx)))
  :hints (("Goal"
    :cases ((equal off 0) (equal off 1) (equal off 2) (equal off 3))
    :use ((:instance s14-row-major-digits (cols 4) (r i) (j 0))
          (:instance s14-row-major-digits (cols 4) (r i) (j 1))
          (:instance s14-row-major-digits (cols 4) (r i) (j 2))
          (:instance s14-row-major-digits (cols 4) (r i) (j 3))
          (:instance s14-m1-gain-and-rotary-products-fit
            (x (tp-read (list :x i) row rom tape))
            (gain (s14-rms-gained-word gain ell i row rom tape))
            (y 0) (cosine 0) (sine 0))
          (:instance m5d-original-div-result-fits-signed64
            (numerator (s14-rms-gained-numerator (tp-read (list :x i) row rom tape)
                         (s14-rms-gained-word gain ell i row rom tape)))
            (denom (tp-read '(:den) row rom tape))))
    :expand ((:free (idx bl st) (s14-reference-span 0 idx bl st rom tape))
             (:free (idx bl st) (s14-reference-span 1 idx bl st rom tape))
             (:free (idx bl st) (s14-reference-span 2 idx bl st rom tape))
             (:free (idx bl st) (s14-reference-span 3 idx bl st rom tape)))
    :in-theory (e/d (m5d-original-scalar-transaction-fits m5d-original-scalar-arguments-fit
                     m5d-original-scalar-value-fits m5d-original-scalar-width
                     tp-rms tp-block tp-decode tp-loop-env tp-product tp-transaction
                     tp-address tp-args tp-index tp-indices tp-get tp-value s14-m1-op
                     s14-rms-gained-word s14-rms-gained-numerator m5d-read-a-scalar-after-an-original-write
                     s14-projection-read-fixed-weight m5d-original-tp-read-is-integer
                     signed-byte-p integer-range-p)
                    (round floor mod s14-rms-read-gain-is-fixed))
    :do-not-induct t))))

(defthmd m5d-fitted-rms-gain-scalar-transactions-fit
  (implies (and (member-equal pc '(6 7 8 9 63 64 65 66 94 95 96 97))
                (m5d-live-coordinate-p pc age i j k ell pos limit))
    (m5d-original-scalar-transaction-fits
      (m5d-fitted-prefix-transaction pc i j k ell pos (stories260k-fixed-rom) tape)))
  :hints (("Goal"
    :use (m5d-scalar-rms-normalization-layout m5d-scalar-rms-normalization-coordinates
          m5d-scalar-rms-normalization-prefix-is-a-short-row-prefix
          (:instance m5d-reached-gain-row-retains-the-original-root-width
            (gain (m5d-site-rms-gain (1- pc))))
          (:instance s14-trained-rms-gain-provenance-bounds-the-actual-multiply-result-and-division-numerator
            (gain (m5d-site-rms-gain (1- pc))))
          (:instance m5d-rms-gain-row-scalar-transaction-fits
            (gain (m5d-site-rms-gain (1- pc))) (off (m5d-scalar-rms-normalize-slot pc))
            (row (s14-reached-rms-coordinate (m5d-site-rms-gain (1- pc)) i ell pos tape))
            (rom (stories260k-fixed-rom))))
    :in-theory (e/d (m5d-fitted-prefix-transaction m5d-scalar-rms-normalize-site-p m5d-site-rms-gain)
                    (m5d-pc-index signed-byte-p s14-rms-gained-word))
    :do-not-induct t)))
