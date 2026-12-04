; The seven original layer projections at their MAC and quantization clocks.
(in-package "ACL2")

(include-book "reference-fitted-scratch-post-store" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reached-dot-prefixes" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom)
  tp-layer tp-attend tp-rope tp-project tp-head tp-position tp-rms tp-get tp-read tp-write
  tp-run-plan tp-run-block tp-decode tp-transaction tp-value s14-m1-op
  s14-reference-span s14-reference-span-is-the-m1-block-suffix s14-projection-entry
  s14-reset-layer-entry s14-m1-layer-state s14-stage-projection s14-stage-project-plan
  m5d-computational-prefix-at-site m5d-live-coordinate-p m5d-hardware-coordinate-p
  m5d-source-block m5d-fitted-prefix-transaction m5d-layout (tau-system))))

(local
 (defund m5d-scratch-projection-kind (pc)
   (case pc
     ((11 12) :wq) ((15 16) :wk) ((19 20) :wv) ((54 55) :wo)
     ((68 69) :w1) ((72 73) :w3) ((85 86) :w2) (otherwise nil))))

(local
 (defund m5d-scratch-projection-mac-p (pc)
   (member-eq pc '(11 15 19 54 68 72 85))))

(local
 (defthmd m5d-scratch-projection-site-layout
  (let* ((w (m5d-scratch-projection-kind pc))
         (stage (s14-stage-projection w))
         (p (s14-stage-project-plan w ell pos))
         (mac (m5d-scratch-projection-mac-p pc))
         (cols (nth 2 stage)))
    (implies w
      (and (natp pc) (<= 2 pc) (< pc 90) stage (posp cols)
           (equal (m5d-pc-dim pc ell pos 0) (nth 1 stage))
           (equal (m5d-pc-dim pc ell pos 1) (if mac cols 1))
           (equal (m5d-pc-dim pc ell pos 2) 1)
           (equal (m5d-source-block pc ell pos) (if mac (cadr p) (caddr p)))
           (implies (and (natp i) (natp j))
             (equal (m5d-pc-index pc ell pos i j 0)
                    (if mac (+ (* i cols) j) (+ (* 2 i) (* 2 j)))))
           (equal (take (car (m5d-layout pc)) (m5d-region-blocks pc ell pos))
                  (append (take (car stage) (tp-layer ell pos)) (if mac (list (car p)) (take 2 p)))))))
  :hints (("Goal"
    :cases ((equal pc 11) (equal pc 12) (equal pc 15) (equal pc 16)
            (equal pc 19) (equal pc 20) (equal pc 54) (equal pc 55)
            (equal pc 68) (equal pc 69) (equal pc 72) (equal pc 73)
            (equal pc 85) (equal pc 86))
    :in-theory (enable m5d-scratch-projection-kind m5d-scratch-projection-mac-p
                       s14-stage-projection s14-stage-project-plan
                       m5d-source-block m5d-pc-index m5d-flat-index m5d-pc-dim m5d-body-width
                       m5d-within-block m5d-layout m5d-local-blocks m5d-region-blocks
                       m5d-source-region tp-layer tp-rms tp-project tp-rope tp-attend tp-block
                       nth nthcdr take)
    :do-not-induct t))))

(local
 (defthm m5d-scratch-projection-site-coordinates
  (let ((w (m5d-scratch-projection-kind pc)))
    (implies (and w (m5d-live-coordinate-p pc age i j k ell pos limit))
      (and (natp i) (< i (nth 1 (s14-stage-projection w))) (natp j)
           (< j (if (m5d-scratch-projection-mac-p pc) (nth 2 (s14-stage-projection w)) 1))
           (equal k 0) (natp ell) (< ell 5) (natp pos) (< pos 128))))
  :rule-classes nil
  :hints (("Goal" :use (m5d-scratch-projection-site-layout)
    :in-theory (e/d (m5d-live-coordinate-p m5d-hardware-coordinate-p)
                    (m5d-pc-slot m5d-pc-dim))
    :do-not-induct t))))

(local
 (defthmd m5d-scratch-projection-site-starts-at-its-trained-prefix
  (let* ((rom (stories260k-fixed-rom))
         (w (m5d-scratch-projection-kind pc))
         (p (s14-stage-project-plan w ell pos))
         (entry (s14-projection-entry w ell pos tape))
         (mac (m5d-scratch-projection-mac-p pc))
         (base (if mac (tp-run-block (tp-count (car p)) (car p) entry rom tape)
                   (tp-run-plan (take 2 p) entry rom tape))))
    (implies (and w (natp pos))
      (equal (m5d-computational-prefix-at-site pc index ell pos rom tape)
             (s14-reference-span index 0 (if mac (cadr p) (caddr p)) base rom tape))))
  :hints (("Goal" :cases ((m5d-scratch-projection-mac-p pc))
    :use (m5d-scratch-projection-site-layout
          (:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
            (rom (stories260k-fixed-rom))))
    :expand ((:free (b st) (tp-run-plan (list b) st (stories260k-fixed-rom) tape))
             (:free (st) (tp-run-plan nil st (stories260k-fixed-rom) tape)))
    :in-theory (e/d (s14-projection-entry s14-m1-layer-state m5d-run-plan-append)
                   (m5d-layout take tp-count m5d-region-blocks m5d-pc-index m5d-within-block))
    :do-not-induct t))))

(local
 (defthmd m5d-scratch-projection-source-survives-clear-and-mac
  (let* ((rom (stories260k-fixed-rom))
         (entry (s14-projection-entry w ell pos tape))
         (stage (s14-stage-projection w))
         (p (s14-stage-project-plan w ell pos))
         (src (nth 4 stage))
         (cleared (tp-run-block (tp-count (car p)) (car p) entry rom tape)))
    (implies (and stage (natp ell) (< ell 5) (natp pos) (< pos 128)
                  (natp lane) (< lane (nth 2 stage)))
      (signed-byte-p 16
        (tp-read (list src lane) (s14-reference-span index 0 (cadr p) cleared rom tape) rom tape))))
  :hints (("Goal"
    :use ((:instance s14-every-projection-reads-an-a16-lane-at-its-own-entry (i lane))
          (:instance m5dp-every-prefix-of-a-bank-preserving-original-block-preserves-the-bank
            (bank (nth 4 (s14-stage-projection w))) (q lane) (i 0) (n index)
            (block (cadr (s14-stage-project-plan w ell pos))) (rom (stories260k-fixed-rom))
            (ram (tp-run-block (tp-count (car (s14-stage-project-plan w ell pos)))
                    (car (s14-stage-project-plan w ell pos)) (s14-projection-entry w ell pos tape)
                    (stories260k-fixed-rom) tape)))
          (:instance s14-any-unwritten-array-survives-an-entire-m1-block
            (addr (list (nth 4 (s14-stage-projection w)) lane))
            (block (car (s14-stage-project-plan w ell pos)))
            (n (tp-count (car (s14-stage-project-plan w ell pos))))
            (ram (s14-projection-entry w ell pos tape)) (rom (stories260k-fixed-rom))))
    :cases ((equal w :wq) (equal w :wk) (equal w :wv) (equal w :wo)
            (equal w :w1) (equal w :w3) (equal w :w2))
    :in-theory (e/d (s14-stage-projection s14-stage-project-plan tp-project tp-block
                     s14-body-does-not-write-bank)
                    (tp-read s14-reference-span signed-byte-p))
    :do-not-induct t))))

(local
 (defthmd m5d-scratch-projection-mac-shape-on-the-canonical-ram
  (let* ((w (m5d-scratch-projection-kind pc)) (s (s14-stage-projection w))
         (rom (stories260k-fixed-rom))
         (ix (m5d-pc-index pc ell pos i j k))
         (ram (m5d-computational-prefix-at-site pc ix ell pos rom tape))
         (dst (list (nth 5 s) i)) (src (list (nth 4 s) j))
         (weight (list :rom w ell i j))
         (args (list (list dst (tp-read dst ram rom tape))
                     (list weight (tp-read weight ram rom tape))
                     (list src (tp-read src ram rom tape)))))
    (implies (and (m5d-scratch-projection-mac-p pc)
                  (m5d-live-coordinate-p pc age i j k ell pos limit))
      (equal (m5d-fitted-prefix-transaction pc i j k ell pos rom tape)
             (list :mac args dst (tp-value :mac args)))))
  :hints (("Goal"
    :use (m5d-scratch-projection-site-layout m5d-scratch-projection-site-coordinates
          (:instance s14-projection-mac-at-every-coordinate
            (w (m5d-scratch-projection-kind pc)) (r i)
            (rows (nth 1 (s14-stage-projection (m5d-scratch-projection-kind pc))))
            (cols (nth 2 (s14-stage-projection (m5d-scratch-projection-kind pc))))
            (src (nth 4 (s14-stage-projection (m5d-scratch-projection-kind pc))))
            (dst (nth 5 (s14-stage-projection (m5d-scratch-projection-kind pc))))
            (div (nth 3 (s14-stage-projection (m5d-scratch-projection-kind pc))))
            (rom (stories260k-fixed-rom))
            (ram (m5d-computational-prefix-at-site pc (m5d-pc-index pc ell pos i j k) ell pos
                   (stories260k-fixed-rom) tape))))
    :cases ((equal pc 11) (equal pc 15) (equal pc 19) (equal pc 54)
            (equal pc 68) (equal pc 72) (equal pc 85))
    :in-theory (enable m5d-fitted-prefix-transaction m5d-scratch-projection-kind
                       m5d-scratch-projection-mac-p s14-stage-project-plan s14-stage-projection
                       s14-m1-op tp-value)
    :do-not-induct t))))

(local
 (defthmd m5d-scratch-projection-live-mac-has-the-bounded-original-bank-prefixes
  (let* ((w (m5d-scratch-projection-kind pc)) (s (s14-stage-projection w))
         (rom (stories260k-fixed-rom)) (ix (m5d-pc-index pc ell pos i j k))
         (before (m5d-computational-prefix-at-site pc ix ell pos rom tape))
         (after (m5d-computational-prefix-at-site pc (1+ ix) ell pos rom tape)))
    (implies (and (m5d-scratch-projection-mac-p pc)
                  (m5d-live-coordinate-p pc age i j k ell pos limit))
      (and (signed-byte-p 40 (tp-read (list (nth 5 s) i) before rom tape))
           (signed-byte-p 16 (tp-read (list (nth 4 s) j) before rom tape))
           (signed-byte-p 40 (tp-read (list (nth 5 s) i) after rom tape))
           (natp ix))))
  :hints (("Goal"
    :use (m5d-scratch-projection-site-layout m5d-scratch-projection-site-coordinates
          (:instance m5d-scratch-projection-site-starts-at-its-trained-prefix
            (index (m5d-pc-index pc ell pos i j k)))
          (:instance m5d-scratch-projection-site-starts-at-its-trained-prefix
            (index (1+ (m5d-pc-index pc ell pos i j k))))
          (:instance s14-every-partial-accumulator-in-all-seven-trained-projections-fits-the-physical-bank
            (w (m5d-scratch-projection-kind pc)) (q i) (n j))
          (:instance s14-every-partial-accumulator-in-all-seven-trained-projections-fits-the-physical-bank
            (w (m5d-scratch-projection-kind pc)) (q i) (n (1+ j)))
          (:instance m5d-scratch-projection-source-survives-clear-and-mac
            (w (m5d-scratch-projection-kind pc)) (lane j) (index (m5d-pc-index pc ell pos i j k))))
    :cases ((equal pc 11) (equal pc 15) (equal pc 19) (equal pc 54)
            (equal pc 68) (equal pc 72) (equal pc 85))
    :in-theory (e/d (m5d-scratch-projection-kind m5d-scratch-projection-mac-p s14-stage-projection)
                    (signed-byte-p s14-dot-scan s14-project-terms))
    :nonlinearp t :do-not-induct t))))


(local
 (defthmd m5d-scratch-projection-live-mac-store-address-and-integer
  (let* ((rom (stories260k-fixed-rom))
         (tx (m5d-fitted-prefix-transaction pc i j k ell pos rom tape))
         (stage (s14-stage-projection (m5d-scratch-projection-kind pc))))
    (implies (and (m5d-scratch-projection-mac-p pc)
                  (m5d-live-coordinate-p pc age i j k ell pos limit))
      (and (equal (nth 2 tx) (list (nth 5 stage) i))
           (integerp (nth 3 tx)))))
  :hints (("Goal"
    :use (m5d-scratch-projection-mac-shape-on-the-canonical-ram)
    :in-theory (union-theories '(tp-value m5d-original-tp-read-is-integer
                     m5d-original-scratch-fit-of-arithmetic-mac-result nth (:e nth)
                     car-cons cdr-cons (:e equal) (:e zp) (:e binary-+))
                    (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd m5d-a16-projection-sources-fit-their-wider-banks
   (implies (signed-byte-p 16 x) (and (signed-byte-p 40 x) (signed-byte-p 56 x)))
   :hints (("Goal" :in-theory (enable signed-byte-p integer-range-p)))))

(defthmd m5d-fitted-layer-projection-mac-scratch-reads-and-writes-fit
  (let* ((rom (stories260k-fixed-rom))
         (tx (m5d-fitted-prefix-transaction pc i j k ell pos rom tape)))
    (implies (and (member-eq pc '(11 15 19 54 68 72 85))
                  (m5d-live-coordinate-p pc age i j k ell pos limit))
      (and (m5d-scratch-write-fits tx)
           (m5d-scratch-arguments-fit bank (cadr tx)))))
  :hints (("Goal"
    :cases ((equal pc 11) (equal pc 15) (equal pc 19) (equal pc 54)
            (equal pc 68) (equal pc 72) (equal pc 85))
    :use (m5d-scratch-projection-live-mac-has-the-bounded-original-bank-prefixes
          m5d-scratch-projection-live-mac-store-address-and-integer
          m5d-scratch-projection-mac-shape-on-the-canonical-ram
          (:instance m5d-fitted-scratch-writeback-matches-its-next-prefix-cell
            (rom (stories260k-fixed-rom))))
    :in-theory (union-theories '(m5d-scratch-projection-mac-p (:e m5d-scratch-projection-mac-p)
                     m5d-scratch-projection-kind (:e m5d-scratch-projection-kind)
                     (:e s14-stage-projection) m5d-scratch-arguments-fit
                     m5d-scratch-write-fits m5d-scratch-value-fits m5d-scratch-type
                     m5d-a16-projection-sources-fit-their-wider-banks endp
                     (:e m5d-scratch-type) member-equal (:e member-equal) nth (:e nth) (:e endp)
                     car-cons cdr-cons (:e equal) (:e zp) (:e binary-+))
                    (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
