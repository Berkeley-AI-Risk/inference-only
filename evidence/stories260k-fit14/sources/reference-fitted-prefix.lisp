(in-package "ACL2")
(include-book "reference-fresh-cache-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "cursor-arguments" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable tp-plan tp-position tp-layer tp-head tp-layers tp-decode
                           tp-count m5d-layout m5d-source-block m5d-remaining-plan
                           m5d-positions m5d-plan-split m5d-prefix-ram (tau-system))))

(defun m5d-earlier-layer-blocks (left total pos)
  (if (zp left) nil
      (append (tp-layer (- 5 total) pos)
              (m5d-earlier-layer-blocks (1- left) (1- total) pos))))

(local
 (defthmd m5d-split-fixed-number-of-layers
   (implies (and (natp k) (natp total) (<= k total))
     (equal (tp-layers total pos)
            (append (m5d-earlier-layer-blocks k total pos)
                    (tp-layers (- total k) pos))))
   :hints (("Goal" :induct (m5d-earlier-layer-blocks k total pos))
           ("Subgoal *1/2" :expand ((tp-layers total pos))))))

(defund m5d-previous-regions (pc ell pos)
  (cond ((< pc 2) (m5d-positions 0 pos))
        ((< pc 90) (append (m5d-positions 0 pos)
                           (m5d-prefix-blocks pos)
                           (m5d-earlier-layer-blocks ell 5 pos)))
        (t (m5d-positions 0 (1+ pos)))))

(defund m5d-prior-clock-blocks (pc ell pos)
  (append (m5d-previous-regions pc ell pos)
          (take (car (m5d-layout pc)) (m5d-region-blocks pc ell pos))))

(local
 (defthmd m5d-position-contains-header-then-five-layers
   (equal (tp-position pos) (append (m5d-prefix-blocks pos) (tp-layers 5 pos)))
   :hints (("Goal" :in-theory (enable tp-position m5d-prefix-blocks take)))))

(local
 (defthmd m5d-full-program-without-the-head-splits-at-the-current-position
   (implies (and (natp pos) (natp limit) (<= pos limit))
     (equal (tp-plan 0 (1+ limit))
            (append (m5d-positions 0 pos)
                    (tp-position pos)
                    (m5d-after-position pos limit))))
   :hints (("Goal" :use ((:instance m5d-plan-split (pos 0) (old pos) (more (1+ (- limit pos)))))
     :in-theory (enable m5d-after-position)
     :expand ((tp-plan pos (1+ (- limit pos)))) :do-not-induct t))))

(local
 (defthmd m5d-full-final-position-and-its-head
   (implies (natp limit)
     (equal (tp-plan 0 (1+ limit))
            (append (m5d-positions 0 (1+ limit)) (tp-head limit))))
   :hints (("Goal" :use ((:instance m5d-plan-split (pos 0) (old (1+ limit)) (more 0)))
     :in-theory (enable m5d-plan-with-zero-positions) :do-not-induct t))))

(local
 (defthmd m5d-current-layer-and-all-later-layers-split-from-the-layer-prefix
   (implies (and (natp ell) (< ell 5))
     (equal (tp-layers 5 pos)
            (append (m5d-earlier-layer-blocks ell 5 pos)
                    (tp-layer ell pos)
                    (tp-layers (- 4 ell) pos))))
   :hints (("Goal" :use ((:instance m5d-split-fixed-number-of-layers (k ell) (total 5)))
     :expand ((tp-layers (- 5 ell) pos)) :do-not-induct t))))

(local
 (defthmd m5d-current-region-has-the-full-plan-split
   (implies (and (natp pc) (< pc 104) (natp ell) (< ell 5)
                 (natp pos) (natp limit) (<= pos limit)
                 (implies (<= 90 pc) (equal pos limit)))
     (equal (tp-plan 0 (1+ limit))
       (append (m5d-previous-regions pc ell pos)
               (m5d-region-blocks pc ell pos)
               (m5d-after-region pc ell pos limit))))
   :hints (("Goal"
      :use (m5d-full-program-without-the-head-splits-at-the-current-position
            m5d-full-final-position-and-its-head
            m5d-position-contains-header-then-five-layers
            m5d-current-layer-and-all-later-layers-split-from-the-layer-prefix)
      :in-theory (e/d (m5d-previous-regions m5d-after-region m5d-region-blocks m5d-source-region)
                     (m5d-prefix-blocks (:e m5d-positions) m5d-after-position))
      :do-not-induct t))))

(local
 (defthmd m5d-presplit-proper-list-extends-by-an-unchanged-tail
  (implies (and (natp block) (consp (nthcdr block region)))
    (equal (append previous (take block region) (nthcdr block region) after)
           (append previous region after)))
  :hints (("Goal"
    :use ((:instance append-of-take-and-nthcdr (n block) (x region)))
    :in-theory (disable nthcdr take append-of-take-and-nthcdr)
    :do-not-induct t))))

(local
 (defthmd m5d-real-region-tail-contains-the-current-block
  (implies (m5d-hardware-coordinate-p pc ell pos limit)
     (and (natp (car (m5d-layout pc)))
          (consp (nthcdr (car (m5d-layout pc)) (m5d-region-blocks pc ell pos)))))
  :hints (("Goal" :use (m5d-source-row-identifies-current-and-following-blocks)
    :in-theory (enable m5d-hardware-coordinate-p m5d-row-law m5d-local-blocks m5d-region-blocks)
    :do-not-induct t))))

(defthmd m5d-full-original-fresh-schedule-splits-at-the-fitted-clock-block
  (implies (m5d-hardware-coordinate-p pc ell pos limit)
    (equal (tp-plan 0 (1+ limit))
           (append (m5d-prior-clock-blocks pc ell pos)
                   (m5d-remaining-plan pc ell pos limit))))
  :hints (("Goal"
    :use (m5d-current-region-has-the-full-plan-split
          m5d-real-region-tail-contains-the-current-block
          (:instance m5d-presplit-proper-list-extends-by-an-unchanged-tail
             (block (car (m5d-layout pc))) (region (m5d-region-blocks pc ell pos))
             (previous (m5d-previous-regions pc ell pos)) (after (m5d-after-region pc ell pos limit))))
    :in-theory (e/d (m5d-prior-clock-blocks m5d-remaining-plan m5d-local-blocks
               m5d-hardware-coordinate-p)
              (m5d-previous-regions m5d-layout m5d-region-blocks m5d-after-region m5d-prefix-blocks nthcdr take
               m5d-flat-index m5d-region-end-p m5d-region-start-p))
    :do-not-induct t)))
