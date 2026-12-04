; Invert the literal fresh schedule so every instruction has fitted coordinates.
(in-package "ACL2")

(include-book "reference-fitted-scratch-post-store" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic-3/top" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/len" :dir :system))
(local (in-theory (disable m5d-layout m5d-source-block m5d-region-blocks m5d-local-blocks
  m5d-prior-clock-blocks m5d-previous-regions m5d-pc-index m5d-pc-dim m5d-pc-slot
  m5d-first-pc m5d-body-width m5d-within-block m5d-live-coordinate-p m5d-hardware-coordinate-p
  tp-layer tp-rms tp-project tp-rope tp-attend tp-head tp-position tp-layers tp-plan tp-count
  tp-run-plan tp-decode tp-transaction tp-read tp-write m5d-fresh-block-prefix-ram m5d-plan-split
  m5d-computational-prefix-at-site s14-reference-span (tau-system))))

(defun m5d-first-instruction-pcs (pc rows)
  (if (endp rows) nil
    (if (equal (nth 3 (car rows)) 0)
        (cons pc (m5d-first-instruction-pcs (1+ pc) (cdr rows)))
      (m5d-first-instruction-pcs (1+ pc) (cdr rows)))))

(defconst *m5d-scratch-first-instruction-pcs*
  (m5d-first-instruction-pcs 0 *m5d-program-layout*))

(local
 (defund m5d-scratch-region-block-law (r off)
  (let* ((first (nth r *m5d-scratch-first-instruction-pcs*))
         (pc (+ first off)))
    (and (natp first) (< first 104) (posp (m5d-body-width first)) (<= (m5d-body-width first) 104)
         (implies (< off (m5d-body-width first))
           (and (natp pc) (< pc 104)
                (equal (m5d-within-block pc) off)
                (equal (m5d-body-width pc) (m5d-body-width first))
                (equal (m5d-first-pc pc) first)
                (equal (m5d-phase pc) (m5d-phase first))
                (equal (m5d-phase pc) (cond ((< r 2) 0) ((< r 45) 1) (t 2)))
                (equal (car (m5d-layout pc)) (cond ((< r 2) r) ((< r 45) (- r 2)) (t (- r 45))))))))))

(local
 (defun m5d-scratch-block-law-offsets (r count)
  (or (zp count)
      (and (m5d-scratch-region-block-law r (1- count))
           (m5d-scratch-block-law-offsets r (1- count))))))

(local
 (defun m5d-scratch-block-law-regions (count)
  (or (zp count)
      (and (m5d-scratch-block-law-offsets (1- count) 104)
           (m5d-scratch-block-law-regions (1- count))))))

(assert-event (and (equal (len *m5d-scratch-first-instruction-pcs*) 53)
                   (m5d-scratch-block-law-regions 53)))

(local
 (defthmd m5d-scratch-block-law-for-region
  (implies (and (natp r) (natp count) (< r count) (m5d-scratch-block-law-regions count))
    (m5d-scratch-block-law-offsets r 104))
  :hints (("Goal" :induct (m5d-scratch-block-law-regions count)
    :in-theory (disable m5d-scratch-block-law-offsets)))))

(local
 (defthmd m5d-scratch-block-law-for-offset
  (implies (and (natp off) (natp count) (< off count) (m5d-scratch-block-law-offsets r count))
    (m5d-scratch-region-block-law r off))
  :hints (("Goal" :induct (m5d-scratch-block-law-offsets r count)))))

(local
 (defthmd m5d-scratch-block-inverse-uses-the-literal-layout
  (implies (and (natp r) (< r 53) (natp off) (< off 104))
    (m5d-scratch-region-block-law r off))
  :hints (("Goal" :use ((:instance m5d-scratch-block-law-for-region (count 53))
                        (:instance m5d-scratch-block-law-for-offset (count 104)))
    :in-theory (union-theories '((:e m5d-scratch-block-law-regions) (:e natp))
                             (theory 'minimal-theory))
    :do-not-induct t))))

(local
 (defthmd m5d-scratch-unpack-one-radix
  (implies (and (natp n) (posp width))
    (let ((q (floor n width)) (r (mod n width)))
      (and (natp q) (natp r) (< r width)
           (equal (+ (* width q) r) n)
           (implies (and (natp rows) (< n (* width rows))) (< q rows)))))
  :hints (("Goal" :in-theory (disable floor mod) :nonlinearp t :do-not-induct t))))

(defund m5d-scratch-block-site (block limit)
  (let* ((head-start (* 217 (1+ limit)))
         (pos (if (< block head-start) (floor block 217) limit))
         (within (mod block 217))
         (ell (if (and (< block head-start) (<= 2 within)) (floor (- within 2) 43) 0))
         (region (cond ((<= head-start block) (+ 45 (- block head-start)))
                       ((< within 2) within)
                       (t (+ 2 (mod (- within 2) 43))))))
    (list region ell pos)))

(local
 (defthm m5d-scratch-block-site-restores-the-block-number
  (let* ((site (m5d-scratch-block-site block limit))
         (r (car site)) (ell (cadr site)) (pos (caddr site)))
    (implies (and (natp block) (natp limit) (< limit 128) (< block (+ (* 217 (1+ limit)) 8)))
      (and (natp r) (< r 53) (natp pos) (<= pos limit) (natp ell) (< ell 5)
           (implies (< r 2) (equal ell 0))
           (implies (<= 45 r) (and (equal ell 0) (equal pos limit)))
           (equal (cond ((< r 2) (+ (* 217 pos) r))
                        ((< r 45) (+ (* 217 pos) (* 43 ell) r))
                        (t (+ (* 217 (1+ pos)) (- r 45)))) block))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance m5d-scratch-unpack-one-radix (n block) (width 217) (rows (1+ limit)))
                        (:instance m5d-scratch-unpack-one-radix (n (- (mod block 217) 2)) (width 43) (rows 5)))
    :in-theory (e/d (m5d-scratch-block-site) (floor mod))
    :do-not-induct t))))

(local
 (defthmd m5d-scratch-all-layers-have-fixed-block-count
  (implies (natp n) (equal (len (tp-layers n pos)) (* 43 n)))
  :hints (("Goal" :induct (tp-layers n pos)
    :in-theory (enable tp-layers s14-cache-block-in-the-real-layer)))))

(local
 (defthmd m5d-scratch-literal-region-lengths
  (and (equal (len (tp-layer ell pos)) 43)
       (equal (len (tp-position pos)) 217)
       (equal (len (tp-head pos)) 8)
       (equal (len (m5d-prefix-blocks pos)) 2))
  :hints (("Goal"
    :in-theory (enable tp-position tp-head tp-layers tp-layer tp-rms tp-project tp-rope tp-attend
                       tp-block m5d-prefix-blocks take m5d-scratch-all-layers-have-fixed-block-count)
    :do-not-induct t))))

(local
 (defthmd m5d-scratch-earlier-layers-length
  (implies (natp n)
    (equal (len (m5d-earlier-layer-blocks n total pos)) (* 43 n)))
  :hints (("Goal" :induct (m5d-earlier-layer-blocks n total pos)
    :in-theory (enable m5d-scratch-literal-region-lengths)))))

(local
 (defthmd m5d-scratch-earlier-positions-length
  (implies (natp n) (equal (len (m5d-positions pos n)) (* 217 n)))
  :hints (("Goal" :induct (m5d-positions pos n)
    :in-theory (enable m5d-scratch-literal-region-lengths)))))

(local
 (defthmd m5d-scratch-fresh-plan-length
   (implies (and (natp count) (natp pos))
     (equal (len (tp-plan pos count)) (+ (* 217 count) 8)))
   :hints (("Goal" :induct (tp-plan pos count)
     :in-theory (e/d (tp-plan m5d-scratch-literal-region-lengths) (m5d-plan-split))))))

(defthmd m5d-scratch-full-fitted-plan-length
  (implies (natp limit) (equal (len (tp-plan 0 (1+ limit))) (+ (* 217 (1+ limit)) 8)))
  :hints (("Goal" :use ((:instance m5d-scratch-fresh-plan-length (pos 0) (count (1+ limit))))
    :in-theory (disable m5d-plan-split)
    :do-not-induct t)))

(defund m5d-scratch-block-coordinates (block off limit)
  (let* ((site (m5d-scratch-block-site block limit))
         (r (car site))
         (first (nth r *m5d-scratch-first-instruction-pcs*)))
    (list (+ first off) (cadr site) (caddr site) first)))

(local
 (defthmd m5d-scratch-block-coordinate-has-the-exact-region-and-relative-offset
  (let* ((site (m5d-scratch-block-site block limit)) (r (car site))
         (coordinate (m5d-scratch-block-coordinates block off limit))
         (pc (car coordinate)) (ell (cadr coordinate)) (pos (caddr coordinate))
         (first (nth 3 coordinate)))
    (implies (and (natp block) (< block (len (tp-plan 0 (1+ limit))))
                  (natp limit) (< limit 128) (natp off)
                  (< off (m5d-body-width first)))
      (and (m5d-hardware-coordinate-p first ell pos limit)
           (m5d-hardware-coordinate-p pc ell pos limit)
           (equal (m5d-within-block pc) off)
           (equal (m5d-body-width pc) (m5d-body-width first))
           (equal (m5d-source-block pc ell pos) (m5d-source-block first ell pos))
           (equal (len (m5d-prior-clock-blocks pc ell pos)) block)
           (equal (car (m5d-layout pc)) (cond ((< r 2) r) ((< r 45) (- r 2)) (t (- r 45)))))))
  :hints (("Goal"
    :use (m5d-scratch-block-site-restores-the-block-number
          (:instance m5d-scratch-block-inverse-uses-the-literal-layout
            (r (car (m5d-scratch-block-site block limit))))
          (:instance m5d-scratch-block-inverse-uses-the-literal-layout
            (r (car (m5d-scratch-block-site block limit))) (off 0)))
    :in-theory (e/d ( m5d-scratch-full-fitted-plan-length m5d-scratch-block-coordinates m5d-scratch-region-block-law m5d-phase
                       m5d-hardware-coordinate-p m5d-source-block m5d-source-region
                       m5d-region-blocks m5d-local-blocks m5d-prior-clock-blocks
                       m5d-previous-regions m5d-scratch-literal-region-lengths
                       m5d-scratch-earlier-positions-length m5d-scratch-earlier-layers-length)
                    (m5d-positions m5d-earlier-layer-blocks nth nthcdr take floor mod))
    :do-not-induct t))))

(local
 (defthmd m5d-scratch-block-first-has-a-positive-bounded-body-width
  (let* ((site (m5d-scratch-block-coordinates block 0 limit)) (first (nth 3 site)))
    (implies (and (natp block) (< block (len (tp-plan 0 (1+ limit))))
                  (natp limit) (< limit 128))
      (and (posp (m5d-body-width first)) (<= (m5d-body-width first) 104))))
  :hints (("Goal" :use (m5d-scratch-block-site-restores-the-block-number
                        (:instance m5d-scratch-block-inverse-uses-the-literal-layout
                          (r (car (m5d-scratch-block-site block limit))) (off 0)))
    :in-theory (enable m5d-scratch-full-fitted-plan-length m5d-scratch-block-coordinates m5d-scratch-region-block-law)
    :do-not-induct t))))

(local
 (defthmd m5d-scratch-original-block-after-an-appended-prefix
  (let* ((full (append prefix tail)) (block (len prefix)) (b (car tail)))
    (implies (and (true-listp prefix) (consp tail))
      (and (< block (len full))
           (equal (nth block full) b)
           (equal (m5d-fresh-block-prefix-ram rom tape full block index)
                  (s14-reference-span index 0 b (tp-run-plan prefix nil rom tape) rom tape)))))
  :hints (("Goal" :use ((:instance consp-by-len (x tail) (n 0)))
    :in-theory (enable m5d-fresh-block-prefix-ram) :do-not-induct t))))

(local
 (defthmd m5d-scratch-prior-clock-blocks-are-a-proper-list
  (true-listp (m5d-prior-clock-blocks pc ell pos))
  :hints (("Goal"
    :in-theory (e/d (m5d-prior-clock-blocks m5d-previous-regions)
                    (m5d-positions m5d-earlier-layer-blocks))
    :do-not-induct t))))

(local
 (defthmd m5d-scratch-legal-prior-blocks-end-at-the-bounded-original-source
  (let* ((full (tp-plan 0 (1+ limit)))
         (before (m5d-prior-clock-blocks pc ell pos))
         (b (m5d-source-block pc ell pos))
         (block (len before)))
    (implies (m5d-hardware-coordinate-p pc ell pos limit)
      (and (< block (len full))
           (equal (nth block full) b)
           (equal (m5d-fresh-block-prefix-ram rom tape full block index)
                  (m5d-computational-prefix-at-site pc index ell pos rom tape)))))
  :hints (("Goal"
    :use (m5d-full-original-fresh-schedule-splits-at-the-fitted-clock-block
          m5d-source-current-block-and-extents
          m5d-scratch-prior-clock-blocks-are-a-proper-list
          (:instance m5d-scratch-original-block-after-an-appended-prefix
            (prefix (m5d-prior-clock-blocks pc ell pos)) (tail (m5d-remaining-plan pc ell pos limit))))
    :in-theory (union-theories '(m5d-computational-prefix-at-site) (theory 'minimal-theory))
    :do-not-induct t))))

(defund m5d-scratch-instruction-coordinate (block index limit)
  (let* ((first (nth 3 (m5d-scratch-block-coordinates block 0 limit)))
         (width (m5d-body-width first))
         (site (m5d-scratch-block-coordinates block (mod index width) limit))
         (pc (car site)) (ell (cadr site)) (pos (caddr site))
         (row (floor index width))
         (nk (m5d-pc-dim pc ell pos 2))
         (nj (m5d-pc-dim pc ell pos 1))
         (ij (floor row nk)))
    (list pc (floor ij nj) (mod ij nj) (mod row nk) ell pos)))

(local
 (defthmd m5d-scratch-unpack-three-radices-and-instruction-offset
  (let* ((row (floor index width)) (off (mod index width))
         (ij (floor row nk)) (k (mod row nk))
         (i (floor ij nj)) (j (mod ij nj)))
    (implies (and (natp index) (posp width) (posp ni) (posp nj) (posp nk)
                  (< index (* width ni nj nk)))
      (and (natp off) (< off width) (natp i) (< i ni)
           (natp j) (< j nj) (natp k) (< k nk)
           (equal (m5d-flat-index off width i j k nj nk) index))))
  :hints (("Goal" :use ((:instance m5d-scratch-unpack-one-radix (n index) (rows (* ni nj nk)))
                        (:instance m5d-scratch-unpack-one-radix (n (floor index width)) (width nk) (rows (* ni nj)))
                        (:instance m5d-scratch-unpack-one-radix (n (floor (floor index width) nk)) (width nj) (rows ni)))
    :in-theory (e/d (m5d-flat-index) (floor mod))
    :nonlinearp t :do-not-induct t))))

(local
 (defthmd m5d-scratch-source-site-slot-and-dimensions-are-positive
  (implies (m5d-hardware-coordinate-p pc ell pos limit)
    (let ((b (m5d-source-block pc ell pos)) (w (m5d-body-width pc))
          (ni (m5d-pc-dim pc ell pos 0)) (nj (m5d-pc-dim pc ell pos 1))
          (nk (m5d-pc-dim pc ell pos 2)))
      (and (posp ni) (posp nj) (posp nk) (< 0 (m5d-pc-slot pc ell pos))
           (equal (tp-count b) (* w ni nj nk)))))
  :hints (("Goal" :use (m5d-source-current-block-and-extents)
    :in-theory (enable m5d-pc-dim m5d-pc-slot tp-slot)
    :do-not-induct t))))

(local
 (defthmd m5d-scratch-unpacked-block-matches-the-actual-schedule-and-prefix
  (let* ((full (tp-plan 0 (1+ limit)))
         (first (nth 3 (m5d-scratch-block-coordinates block 0 limit)))
         (width (m5d-body-width first))
         (site (m5d-scratch-block-coordinates block (mod index width) limit))
         (pc (car site)) (ell (cadr site)) (pos (caddr site)))
    (implies (and (natp block) (< block (len full)) (natp index) (natp limit) (< limit 128))
      (and (m5d-hardware-coordinate-p pc ell pos limit)
           (posp width) (equal (m5d-body-width pc) width)
           (equal (m5d-within-block pc) (mod index width))
           (equal (m5d-source-block pc ell pos) (nth block full))
           (equal (m5d-fresh-block-prefix-ram rom tape full block index)
                  (m5d-computational-prefix-at-site pc index ell pos rom tape)))))
  :hints (("Goal"
    :use (m5d-scratch-block-first-has-a-positive-bounded-body-width
          (:instance m5d-scratch-unpack-one-radix (n index)
            (width (m5d-body-width (nth 3 (m5d-scratch-block-coordinates block 0 limit)))))
          (:instance m5d-scratch-block-coordinate-has-the-exact-region-and-relative-offset
            (off (mod index (m5d-body-width (nth 3 (m5d-scratch-block-coordinates block 0 limit))))))
          (:instance m5d-scratch-legal-prior-blocks-end-at-the-bounded-original-source
            (pc (car (m5d-scratch-block-coordinates block
                  (mod index (m5d-body-width (nth 3 (m5d-scratch-block-coordinates block 0 limit)))) limit)))
            (ell (cadr (m5d-scratch-block-coordinates block
                   (mod index (m5d-body-width (nth 3 (m5d-scratch-block-coordinates block 0 limit)))) limit)))
            (pos (caddr (m5d-scratch-block-coordinates block
                   (mod index (m5d-body-width (nth 3 (m5d-scratch-block-coordinates block 0 limit)))) limit)))))
    :in-theory (e/d (m5d-scratch-block-coordinates) (floor mod))
    :do-not-induct t))))

(local
 (defthmd m5d-scratch-unpacked-clock-is-live-and-recovers-the-index
  (let* ((w (m5d-body-width pc))
         (nj (m5d-pc-dim pc ell pos 1))
         (nk (m5d-pc-dim pc ell pos 2))
         (row (floor index w)) (ij (floor row nk))
         (i (floor ij nj)) (j (mod ij nj)) (k (mod row nk)))
    (implies (and (m5d-hardware-coordinate-p pc ell pos limit)
                  (posp w) (natp index) (< index (tp-count (m5d-source-block pc ell pos)))
                  (equal (m5d-within-block pc) (mod index w)))
      (and (m5d-live-coordinate-p pc 0 i j k ell pos limit)
           (equal (m5d-pc-index pc ell pos i j k) index))))
  :hints (("Goal"
    :use (m5d-scratch-source-site-slot-and-dimensions-are-positive
          (:instance m5d-scratch-unpack-three-radices-and-instruction-offset
            (width (m5d-body-width pc))
            (ni (m5d-pc-dim pc ell pos 0)) (nj (m5d-pc-dim pc ell pos 1))
            (nk (m5d-pc-dim pc ell pos 2))))
    :in-theory (e/d (m5d-live-coordinate-p m5d-pc-index)
                    (floor mod m5d-flat-index))
    :do-not-induct t))))

(defthmd m5d-fresh-original-scratch-clock-is-at-a-legal-fitted-coordinate
  (let* ((full (tp-plan 0 (1+ limit))) (b (nth block full))
         (site (m5d-scratch-instruction-coordinate block index limit))
         (pc (nth 0 site)) (i (nth 1 site)) (j (nth 2 site)) (k (nth 3 site))
         (ell (nth 4 site)) (pos (nth 5 site)))
    (implies (and (natp block) (< block (len full)) (natp index) (< index (tp-count b))
                  (natp limit) (< limit 128))
      (and (m5d-live-coordinate-p pc 0 i j k ell pos limit)
           (equal (m5d-source-block pc ell pos) b)
           (equal (m5d-pc-index pc ell pos i j k) index)
           (equal (m5d-fresh-block-prefix-ram rom tape full block index)
                  (m5d-computational-prefix-at-site pc index ell pos rom tape)))))
  :hints (("Goal"
    :use (m5d-scratch-unpacked-block-matches-the-actual-schedule-and-prefix
          (:instance m5d-scratch-unpacked-clock-is-live-and-recovers-the-index
            (pc (nth 0 (m5d-scratch-instruction-coordinate block index limit)))
            (ell (nth 4 (m5d-scratch-instruction-coordinate block index limit)))
            (pos (nth 5 (m5d-scratch-instruction-coordinate block index limit)))))
    :in-theory (e/d (m5d-scratch-instruction-coordinate)
                    (floor mod m5d-scratch-full-fitted-plan-length))
    :do-not-induct t)))

(defthmd m5d-a-legal-scratch-clock-prefix-is-a-fresh-original-block-prefix
  (let* ((full (tp-plan 0 (1+ limit))) (block (len (m5d-prior-clock-blocks pc ell pos)))
         (index (m5d-pc-index pc ell pos i j k)))
    (implies (m5d-live-coordinate-p pc age i j k ell pos limit)
      (and (< block (len full)) (natp index) (< index (tp-count (nth block full)))
           (equal (m5d-computational-prefix-at-site pc index ell pos rom tape)
                  (m5d-fresh-block-prefix-ram rom tape full block index)))))
  :hints (("Goal"
    :use (m5d-live-index-and-slot-of-current-plan
          (:instance m5d-scratch-legal-prior-blocks-end-at-the-bounded-original-source
            (index (m5d-pc-index pc ell pos i j k))))
    :in-theory (enable m5d-live-law m5d-live-coordinate-p)
    :do-not-induct t)))
