(in-package "ACL2")
(include-book "cursor-transition" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "std/lists/append" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable m5d-prefix-blocks tp-plan tp-position tp-head tp-layer tp-layers tp-count tp-product m5d-logical-cursor m5d-pc-index m5d-pc-slot m5d-live-law m5d-live-coordinate-p m5d-positive-blocks m5d-digit-p m5d-digits-p m5d-pc-dim m5d-first-pc m5d-layout m5d-body-width m5d-within-block m5d-remaining-plan m5d-source-block m5d-slot-for-index m5d-program-cursor-p)))
(local (defthm m5d-positive-append
 (implies (and (m5d-positive-blocks a) (m5d-positive-blocks b)) (m5d-positive-blocks (append a b)))
 :hints (("Goal" :induct (append a b) :in-theory (enable m5d-positive-blocks)))))
(local (defthm m5d-positive-nthcdr
 (implies (m5d-positive-blocks a) (m5d-positive-blocks (nthcdr n a)))
 :hints (("Goal" :induct (nthcdr n a) :in-theory (enable m5d-positive-blocks)))))
(local (defthm m5d-positive-header (m5d-positive-blocks (m5d-prefix-blocks pos))
 :hints (("Goal" :in-theory (enable m5d-positive-blocks m5d-prefix-blocks tp-position tp-block take tp-count tp-product)))))
(local (defthm m5d-positive-layer (m5d-positive-blocks (tp-layer ell pos))
 :hints (("Goal" :in-theory (enable m5d-positive-blocks tp-layer tp-count tp-product tp-rms tp-project tp-rope tp-attend tp-block)))))
(local (defthm m5d-positive-layers (m5d-positive-blocks (tp-layers n pos))
 :hints (("Goal" :induct (tp-layers n pos) :in-theory (enable m5d-positive-blocks tp-layers)))))
(local (defthm m5d-positive-head (m5d-positive-blocks (tp-head pos))
 :hints (("Goal" :in-theory (enable m5d-positive-blocks tp-head tp-rms tp-count tp-product tp-block)))))
(defthm m5d-all-blocks-remaining-from-any-hardware-coordinate-are-positive
 (m5d-positive-blocks (m5d-remaining-plan pc ell pos limit))
 :hints (("Goal" :in-theory (enable m5d-remaining-plan m5d-local-blocks m5d-region-blocks m5d-after-position m5d-after-region))))
(defthm m5d-legal-motion-has-valid-actual-plan-cursor
 (implies (m5d-live-coordinate-p pc age i j k ell pos limit)
   (m5d-program-cursor-p (m5d-logical-cursor (list 1 0 pc age i j k ell pos limit))))
 :hints (("Goal" :use (m5d-live-index-and-slot-of-current-plan)
  :in-theory (enable m5d-program-cursor-p m5d-live-law m5d-logical-cursor m5d-pc-index m5d-pc-dim m5d-within-block m5d-body-width)
  :do-not-induct t)) :rule-classes nil)
(defthm m5d-decoded-clock-decrements-source-budget
 (implies (m5d-live-coordinate-p pc age i j k ell pos limit)
  (equal (m5d-clock-budget (m5d-logical-cursor (m5d-pc-target pc age i j k ell pos limit)))
         (1- (m5d-clock-budget (m5d-logical-cursor (list 1 0 pc age i j k ell pos limit))))))
 :hints (("Goal" :use (m5d-target-projects-to-the-next-source-clock m5d-legal-motion-has-valid-actual-plan-cursor
     (:instance m5d-exact-program-clock-decreases-by-one (p (m5d-remaining-plan pc ell pos limit))
                (n (m5d-pc-index pc ell pos i j k))))
    :in-theory (e/d (m5d-logical-cursor m5d-pc-index m5d-pc-dim m5d-within-block m5d-body-width)
       (m5d-exact-program-clock-decreases-by-one m5d-clock-budget m5d-next-program-cursor m5d-pc-target m5d-flat-index))
    :do-not-induct t)) :rule-classes nil)


