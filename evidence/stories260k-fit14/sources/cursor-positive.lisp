(in-package "ACL2")
(include-book "cursor-budget" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic-3/top" :dir :system))
(local (in-theory (disable m5d-slot-for-index m5d-index-clocks tp-plan-clocks tp-body-clocks tp-slot tp-count tp-decode)))
(local (defthm m5d-body-clocks-natural (natp (tp-body-clocks body))
 :hints (("Goal" :induct (tp-body-clocks body) :in-theory (enable tp-body-clocks tp-slot))) :rule-classes :type-prescription))
(local (defthm m5d-plan-clocks-natural (natp (tp-plan-clocks p))
 :hints (("Goal" :induct (tp-plan-clocks p) :in-theory (enable tp-plan-clocks))) :rule-classes :type-prescription))
(local (defthm m5d-clocked-body-head
 (implies (and (natp r) (< r (len b)))
  (<= (tp-slot (car (nth r b))) (tp-body-clocks (nthcdr r b))))
 :hints (("Goal" :induct (nthcdr r b) :in-theory (enable nth nthcdr tp-body-clocks))) :rule-classes nil))
(local (defthm m5d-floor-below-full
 (implies (and (natp n) (posp w) (natp reps) (< n (* w reps)))
          (< (floor n w) reps)) :hints (("Goal" :nonlinearp t)) :rule-classes nil))
(local (defthm m5d-budget-combine
 (implies (and (natp body) (integerp q) (integerp reps) (< q reps) (<= slot tail))
    (<= slot (+ (* (- reps (1+ q)) body) tail))) :hints (("Goal" :nonlinearp t)) :rule-classes nil))
(local (defthm m5d-clocks-exceed-age
 (implies (and (natp n) (< n (tp-count b)))
   (<= (m5d-slot-for-index b n) (m5d-index-clocks b n)))
 :hints (("Goal" :use ((:instance m5d-floor-below-full (w (len (cadr b))) (reps (tp-product (car b))))
             (:instance m5d-budget-combine (body (tp-body-clocks (cadr b))) (q (floor n (len (cadr b))))
              (reps (tp-product (car b))) (slot (tp-slot (car (nth (mod n (len (cadr b))) (cadr b))))) (tail (tp-body-clocks (nthcdr (mod n (len (cadr b))) (cadr b)))))
             (:instance m5d-clocked-body-head (b (cadr b)) (r (mod n (len (cadr b))))))
          :in-theory (enable tp-count m5d-index-clocks m5d-slot-for-index) :nonlinearp t)) :rule-classes nil))
(defthm m5d-running-program-has-positive-remaining-clocks
 (implies (m5d-program-cursor-p (list p n age)) (posp (m5d-clock-budget (list p n age))))
 :hints (("Goal" :use ((:instance m5d-clocks-exceed-age (b (car p))))
          :in-theory (enable m5d-clock-budget m5d-program-cursor-p m5d-index-clocks)
          :nonlinearp t :do-not-induct t)) :rule-classes nil)
(defthm m5d-running-hardware-coordinate-has-positive-budget
 (implies (m5d-live-coordinate-p pc age i j k ell pos limit)
          (posp (m5d-clock-budget (m5d-logical-cursor (list 1 0 pc age i j k ell pos limit)))))
 :hints (("Goal" :use (m5d-legal-motion-has-valid-actual-plan-cursor
     (:instance m5d-running-program-has-positive-remaining-clocks (p (m5d-remaining-plan pc ell pos limit)) (n (m5d-pc-index pc ell pos i j k))))
       :in-theory (e/d (m5d-logical-cursor m5d-pc-index m5d-pc-dim m5d-within-block m5d-body-width)
                       (m5d-clock-budget m5d-program-cursor-p m5d-live-coordinate-p m5d-layout m5d-source-block m5d-remaining-plan m5d-flat-index))
       :do-not-induct t)) :rule-classes nil)


