(in-package "ACL2")

(include-book "stage-47/reached-product-projection/reached-product-projection" :dir :fit14-model-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom) tp-read
    tp-project s14-reference-span s14-project-terms s14-projection-entry s14-project-rows-run (tau-system))))
(defthmd s260-the-earlier-projection-rows-preserve-the-source-vector
 (implies (and (natp n) (natp r) (natp ell) (posp cols)
       (not (eq src dst)) (not (eq src :rom)) (not (member-eq dst '(:rom :tape))))
   (equal (s14-project-terms p k w src ell q (s14-project-rows-run n r w src dst rows cols div ell pos ram rom tape) rom tape)
          (s14-project-terms p k w src ell q ram rom tape)))
 :hints (("Goal" :induct (s14-project-rows-run n r w src dst rows cols div ell pos ram rom tape)
    :in-theory (enable s14-project-rows-run))
   ("Subgoal *1/2" :use ((:instance s14-projection-row-preserves-all-inputs-and-other-output-coordinates (n cols) (j 0)))
     :in-theory (enable s14-project-rows-run) :do-not-induct t)))
(defthmd s260-projection-terms-at-one-column-have-the-source-value
 (implies (natp j)
   (equal (cadar (s14-project-terms 1 j w src ell q ram rom tape)) (tp-read (list src j) ram rom tape)))
 :hints (("Goal" :expand ((s14-project-terms 1 j w src ell q ram rom tape))
    :in-theory (enable s14-project-terms))))

(defund s260-trained-projection-cleared-rows (w ell pos tape)
 (let* ((s (s14-stage-projection w)) (p (s14-stage-project-plan w ell pos)))
   (s14-reference-span (nth 1 s) 0 (car p) (s14-projection-entry w ell pos tape) (stories260k-fixed-rom) tape)))
(defund s260-trained-projection-before-dot-row (i w ell pos tape)
 (let* ((s (s14-stage-projection w)) (rom (stories260k-fixed-rom)))
   (s14-project-rows-run i 0 w (nth 4 s) (nth 5 s) (nth 1 s) (nth 2 s) (nth 3 s) ell pos
     (s260-trained-projection-cleared-rows w ell pos tape) rom tape)))
(defthmd s260-the-trained-projection-row-starts-with-zero-and-retains-the-trained-terms
 (let* ((s (s14-stage-projection w)) (seed (s260-trained-projection-before-dot-row i w ell pos tape))
        (rom (stories260k-fixed-rom)))
  (implies (and s (natp ell) (< ell 5) (natp pos) (< pos 128) (natp i) (< i (nth 1 s)))
    (and (equal (tp-read (list (nth 5 s) i) seed rom tape) 0)
      (equal (s14-project-terms n j w (nth 4 s) ell i seed rom tape)
             (s14-project-terms n j w (nth 4 s) ell i (s14-projection-entry w ell pos tape) rom tape)))))
 :hints (("Goal" :use (s14-seven-stage-projections-have-all-reference-parameters
   (:instance s14-clear-span-every-projection-coordinate (q i) (i 0) (n (nth 1 (s14-stage-projection w)))
      (src (nth 4 (s14-stage-projection w))) (dst (nth 5 (s14-stage-projection w)))
      (rows (nth 1 (s14-stage-projection w))) (cols (nth 2 (s14-stage-projection w))) (div (nth 3 (s14-stage-projection w)))
      (ram (s14-projection-entry w ell pos tape)) (rom (stories260k-fixed-rom)))
   (:instance s14-clear-span-preserves-every-project-input (i 0) (n (nth 1 (s14-stage-projection w))) (q i) (p n)
      (src (nth 4 (s14-stage-projection w))) (dst (nth 5 (s14-stage-projection w)))
      (rows (nth 1 (s14-stage-projection w))) (cols (nth 2 (s14-stage-projection w))) (div (nth 3 (s14-stage-projection w)))
      (ram (s14-projection-entry w ell pos tape)) (rom (stories260k-fixed-rom)))
   (:instance s14-all-projection-rows-compute-their-own-dot (n i) (q i) (r 0)
      (src (nth 4 (s14-stage-projection w))) (dst (nth 5 (s14-stage-projection w)))
      (rows (nth 1 (s14-stage-projection w))) (cols (nth 2 (s14-stage-projection w))) (div (nth 3 (s14-stage-projection w)))
      (ram (s260-trained-projection-cleared-rows w ell pos tape)) (rom (stories260k-fixed-rom)))
   (:instance s260-the-earlier-projection-rows-preserve-the-source-vector (n i) (q i) (r 0) (p n) (k j)
      (src (nth 4 (s14-stage-projection w))) (dst (nth 5 (s14-stage-projection w)))
      (rows (nth 1 (s14-stage-projection w))) (cols (nth 2 (s14-stage-projection w))) (div (nth 3 (s14-stage-projection w)))
      (ram (s260-trained-projection-cleared-rows w ell pos tape)) (rom (stories260k-fixed-rom))))
   :in-theory (e/d (s260-trained-projection-before-dot-row s260-trained-projection-cleared-rows s14-stage-project-plan)
     (s14-stage-projection s14-project-terms s14-project-rows-run s14-projection-entry s14-dot-scan)) :do-not-induct t)))

(defthmd s260-the-projection-trains-every-coefficient-and-activation-in-the-dot-prefix
 (let* ((s (s14-stage-projection w)) (rom (stories260k-fixed-rom)) (src (nth 4 s))
        (seed (s260-trained-projection-before-dot-row i w ell pos tape)))
  (implies (and s (natp ell) (< ell 5) (natp pos) (< pos 128) (natp i) (< i (nth 1 s)) (natp j) (< j (nth 2 s)))
    (s14-dot-inputsp (s14-project-terms j 0 w src ell i seed rom tape) 10 16)))
 :hints (("Goal" :use (s14-seven-stage-projections-have-all-reference-parameters
       (:instance s260-the-trained-projection-row-starts-with-zero-and-retains-the-trained-terms (n j) (j 0))
       (:instance s14-every-trained-projection-has-a-full-span-of-a16-inputs (n j) (j 0))
       (:instance s14-fixed-w10-row-needs-only-the-activation-bound
            (n j) (j 0) (src (nth 4 (s14-stage-projection w))) (r i) (ram (s14-projection-entry w ell pos tape))))
   :in-theory (disable s14-stage-projection s14-dot-inputsp s14-project-terms s14-a16-source-span-p s260-trained-projection-before-dot-row)
   :do-not-induct t)))
(defthmd s260-a-partial-trained-projection-has-a-signed40-accumulator-and-a16-activation
 (let* ((s (s14-stage-projection w)) (rom (stories260k-fixed-rom)) (src (nth 4 s)) (dst (nth 5 s)) (cols (nth 2 s))
        (block (cadr (s14-stage-project-plan w ell pos))) (seed (s260-trained-projection-before-dot-row i w ell pos tape))
        (at (s14-reference-span j (* i cols) block seed rom tape)))
  (implies (and s (natp ell) (< ell 5) (natp pos) (< pos 128) (natp i) (< i (nth 1 s)) (natp j) (< j cols))
    (and (signed-byte-p 40 (tp-read (list dst i) at rom tape))
         (signed-byte-p 16 (tp-read (list src j) at rom tape)))))
 :hints (("Goal" :use (s14-seven-stage-projections-have-all-reference-parameters
       (:instance s260-the-trained-projection-row-starts-with-zero-and-retains-the-trained-terms (n 1))
       s260-the-projection-trains-every-coefficient-and-activation-in-the-dot-prefix
       (:instance s14-every-projection-reads-an-a16-lane-at-its-own-entry (i j))
       (:instance s14-real-m1-projection-row-prefix-fits-the-40-bit-bank (n j) (r i) (ram (s260-trained-projection-before-dot-row i w ell pos tape)) (rom (stories260k-fixed-rom)) (src (nth 4 (s14-stage-projection w))) (dst (nth 5 (s14-stage-projection w))) (rows (nth 1 (s14-stage-projection w))) (cols (nth 2 (s14-stage-projection w))) (div (nth 3 (s14-stage-projection w))))
       (:instance s14-projection-row-preserves-all-inputs-and-other-output-coordinates
          (n j) (j 0) (p 1) (k j) (q i) (r i) (ram (s260-trained-projection-before-dot-row i w ell pos tape)) (rom (stories260k-fixed-rom)) (src (nth 4 (s14-stage-projection w))) (dst (nth 5 (s14-stage-projection w))) (rows (nth 1 (s14-stage-projection w))) (cols (nth 2 (s14-stage-projection w))) (div (nth 3 (s14-stage-projection w))))
       (:instance s260-projection-terms-at-one-column-have-the-source-value (src (nth 4 (s14-stage-projection w))) (q i) (rom (stories260k-fixed-rom))
            (ram (s14-reference-span j (* i (nth 2 (s14-stage-projection w))) (cadr (s14-stage-project-plan w ell pos)) (s260-trained-projection-before-dot-row i w ell pos tape) (stories260k-fixed-rom) tape)))
       (:instance s260-projection-terms-at-one-column-have-the-source-value (src (nth 4 (s14-stage-projection w))) (q i) (rom (stories260k-fixed-rom)) (ram (s14-projection-entry w ell pos tape))))
   :in-theory (e/d (s14-stage-project-plan)
                    (s14-stage-projection signed-byte-p s14-project-terms s14-dot-inputsp s14-reference-span
                     s260-trained-projection-before-dot-row s14-dot-scan))
   :do-not-induct t)))

(defund s260-projection-mac-kind (pc)
 (case pc (11 :wq) (15 :wk) (19 :wv) (54 :wo) (68 :w1) (72 :w3) (85 :w2) (otherwise nil)))
(defthmd s260-each-projection-mac-follows-the-projection-clear-and-linearizes-the-reached-row
 (let* ((w (s260-projection-mac-kind pc)) (s (s14-stage-projection w)) (p (s14-stage-project-plan w ell pos)))
  (implies w
     (and s (equal (m5d-source-block pc ell pos) (cadr p))
          (equal (take (car (m5d-layout pc)) (m5d-region-blocks pc ell pos))
                 (append (take (car s) (tp-layer ell pos)) (list (car p))))
          (implies (m5d-live-coordinate-p pc age i j k ell pos limit)
            (and (natp i) (natp j) (< i (nth 1 s)) (< j (nth 2 s))
                 (natp ell) (< ell 5) (natp pos) (< pos 128)
                 (equal (m5d-pc-index pc ell pos i j k) (+ (* i (nth 2 s)) j)))))))
 :hints (("Goal" :cases ((equal pc 11) (equal pc 15) (equal pc 19) (equal pc 54) (equal pc 68) (equal pc 72) (equal pc 85))
    :in-theory (e/d (s260-projection-mac-kind s14-stage-projection s14-stage-project-plan m5d-live-coordinate-p
              m5d-hardware-coordinate-p m5d-source-block m5d-pc-index m5d-flat-index m5d-pc-dim m5d-body-width m5d-within-block
              m5d-layout m5d-local-blocks m5d-region-blocks m5d-source-region tp-layer tp-rms tp-project tp-rope tp-attend tp-block take nth nthcdr)
             (m5d-pc-slot tp-read tp-run-plan s14-reference-span))
    :do-not-induct t)))
(defthmd s260-projection-mac-sites-are-inside-the-layer-program
 (implies (s260-projection-mac-kind pc) (and (natp pc) (<= 2 pc) (< pc 90)))
 :hints (("Goal" :in-theory (enable s260-projection-mac-kind))))

(defthmd s260-the-single-projection-clear-block-establishes-the-cleared-rows
 (let* ((p (s14-stage-project-plan w ell pos)) (rom (stories260k-fixed-rom)) (entry (s14-projection-entry w ell pos tape)))
   (implies (s14-stage-projection w)
     (equal (tp-run-plan (list (car p)) entry rom tape) (s260-trained-projection-cleared-rows w ell pos tape))))
 :hints (("Goal" :do-not '(preprocess) :use
    (s14-seven-stage-projections-have-all-reference-parameters
     (:instance s14-project-clear-and-mac-counts
       (src (nth 4 (s14-stage-projection w))) (dst (nth 5 (s14-stage-projection w)))
       (rows (nth 1 (s14-stage-projection w))) (cols (nth 2 (s14-stage-projection w))) (div (nth 3 (s14-stage-projection w)))))
    :expand ((:free (a ram) (tp-run-plan (list a) ram (stories260k-fixed-rom) tape))
             (:free (ram) (tp-run-plan nil ram (stories260k-fixed-rom) tape)))
    :in-theory (e/d (s260-trained-projection-cleared-rows s14-stage-project-plan s14-reference-span-is-the-m1-block-suffix)
                     (tp-run-plan s14-stage-projection s14-reference-span tp-project tp-count))
    :do-not-induct t)))
(defthmd s260-the-reached-projection-prefix-starts-after-the-exact-clear-span
 (let* ((w (s260-projection-mac-kind pc)) (rom (stories260k-fixed-rom)))
  (implies (and w (natp pos))
   (equal (m5d-computational-prefix-at-site pc index ell pos rom tape)
          (s14-reference-span index 0 (cadr (s14-stage-project-plan w ell pos)) (s260-trained-projection-cleared-rows w ell pos tape) rom tape))))
 :hints (("Goal" :do-not '(preprocess) :use
      (s260-projection-mac-sites-are-inside-the-layer-program
       s260-each-projection-mac-follows-the-projection-clear-and-linearizes-the-reached-row
       (:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region (rom (stories260k-fixed-rom)))
       (:instance s260-the-single-projection-clear-block-establishes-the-cleared-rows (w (s260-projection-mac-kind pc))))
   :in-theory (union-theories '(m5d-run-plan-append s14-projection-entry s14-m1-layer-state
       natp (:e <) (:e equal) (:e consp) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not-induct t)))

(defthmd s260-the-live-projection-reads-its-actual-signed40-and-a16-words
 (let* ((w (s260-projection-mac-kind pc)) (s (s14-stage-projection (s260-projection-mac-kind pc))) (rom (stories260k-fixed-rom))
        (ix (m5d-pc-index pc ell pos i j k))
        (state (m5d-computational-prefix-at-site pc ix ell pos rom tape)))
  (implies (and w (m5d-live-coordinate-p pc age i j k ell pos limit))
    (and (natp i) (natp j)
         (signed-byte-p 40 (tp-read (list (nth 5 s) i) state rom tape))
         (signed-byte-p 16 (tp-read (list (nth 4 s) j) state rom tape)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-each-projection-mac-follows-the-projection-clear-and-linearizes-the-reached-row
      (:instance s260-the-reached-projection-prefix-starts-after-the-exact-clear-span (index (m5d-pc-index pc ell pos i j k)))
      (:instance s14-seven-stage-projections-have-all-reference-parameters (w (s260-projection-mac-kind pc)))
      (:instance s14-reference-span-split (i 0) (n (* i (nth 2 (s14-stage-projection (s260-projection-mac-kind pc))))) (m j)
          (block (cadr (s14-stage-project-plan (s260-projection-mac-kind pc) ell pos))) (ram (s260-trained-projection-cleared-rows (s260-projection-mac-kind pc) ell pos tape))
          (rom (stories260k-fixed-rom)))
      (:instance s14-projection-grouping-preserves-the-real-block-order
        (n i) (r 0) (w (s260-projection-mac-kind pc)) (ram (s260-trained-projection-cleared-rows (s260-projection-mac-kind pc) ell pos tape)) (rom (stories260k-fixed-rom)) (src (nth 4 (s14-stage-projection (s260-projection-mac-kind pc)))) (dst (nth 5 (s14-stage-projection (s260-projection-mac-kind pc)))) (rows (nth 1 (s14-stage-projection (s260-projection-mac-kind pc)))) (cols (nth 2 (s14-stage-projection (s260-projection-mac-kind pc)))) (div (nth 3 (s14-stage-projection (s260-projection-mac-kind pc)))))
      (:instance s260-a-partial-trained-projection-has-a-signed40-accumulator-and-a16-activation (w (s260-projection-mac-kind pc))))
    :in-theory (e/d (s14-stage-project-plan s260-trained-projection-before-dot-row)
                   (s14-stage-projection m5d-live-coordinate-p m5d-pc-index m5d-computational-prefix-at-site
                    s14-reference-span s14-project-rows-run signed-byte-p s260-projection-mac-kind))
    :nonlinearp t :do-not-induct t)))
