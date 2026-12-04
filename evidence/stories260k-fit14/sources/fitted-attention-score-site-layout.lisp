; Locate the two attention score-read sites in the audited M1 program.
(in-package "ACL2")

(include-book "cursor-transition" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)

(defthmd m5d-score-mac-and-probability-difference-use-the-original-blocks
  (let ((attend (tp-attend ell pos))
        (layers (tp-layer ell pos)))
    (and (equal (m5d-source-block 43 ell pos) (nth 3 attend))
         (equal (take (car (m5d-layout 43)) (m5d-region-blocks 43 ell pos))
                (append (take 15 layers) (take 3 attend)))
         (equal (m5d-source-block 47 ell pos) (nth 5 attend))
         (equal (take (car (m5d-layout 47)) (m5d-region-blocks 47 ell pos))
                (append (take 15 layers) (take 5 attend)))))
  :hints (("Goal"
    :in-theory (enable m5d-layout m5d-source-block m5d-local-blocks m5d-region-blocks
                       m5d-source-region tp-layer tp-rms tp-project tp-rope tp-attend tp-block
                       nth nthcdr take)
    :do-not-induct t)))

(local
 (defthmd m5d-score-reader-block-dimensions
   (let ((length (1+ (nfix pos))))
     (and (equal (m5d-pc-dim 43 ell pos 0) 8)
          (equal (m5d-pc-dim 43 ell pos 1) length)
          (equal (m5d-pc-dim 43 ell pos 2) 8)
          (equal (m5d-pc-dim 47 ell pos 0) 8)
          (equal (m5d-pc-dim 47 ell pos 1) length)
          (equal (m5d-pc-dim 47 ell pos 2) 1)))
   :hints (("Goal" :use (m5d-score-mac-and-probability-difference-use-the-original-blocks)
     :in-theory (e/d (m5d-pc-dim tp-attend tp-block) (m5d-source-block))
     :do-not-induct t))))

(defthmd m5d-live-score-readers-use-the-selected-head-time-and-dot-coordinate
  (implies (and (member-equal pc '(43 47)) (m5d-live-coordinate-p pc age i j k ell pos limit))
    (and (natp i) (< i 8) (natp j) (<= j pos) (natp k) (< k (if (equal pc 43) 8 1))
         (natp ell) (< ell 5) (natp pos) (< pos 128)
         (equal (m5d-pc-index pc ell pos i j k)
                (if (equal pc 43)
                    (+ k (* 8 (+ j (* i (1+ pos)))))
                  (* 3 (+ j (* i (1+ pos))))))))
  :hints (("Goal"
    :use (m5d-score-reader-block-dimensions)
    :cases ((equal pc 43))
    :in-theory (e/d (m5d-live-coordinate-p m5d-hardware-coordinate-p m5d-pc-index
                      m5d-flat-index m5d-body-width m5d-within-block m5d-layout)
                    (m5d-pc-dim m5d-pc-slot m5d-source-block))
    :do-not-induct t)))
