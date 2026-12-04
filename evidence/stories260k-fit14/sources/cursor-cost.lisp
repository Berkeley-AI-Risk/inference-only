(in-package "ACL2")
(include-book "controls" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "engine-numerical" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic-3/top" :dir :system))
(local (in-theory (disable tp-engine tp-transaction tp-decode tp-read tp-write tp-args tp-value tp-get tp-set tp-reply
                    tp-run-block tp-run-plan tp-position tp-layer tp-layers tp-head tp-plan tp-plan-clocks tp-body-clocks)))
(defthm m5d-plan-clocks-append
 (equal (tp-plan-clocks (append a b)) (+ (tp-plan-clocks a) (tp-plan-clocks b)))
 :hints (("Goal" :induct (tp-plan-clocks a) :in-theory (enable tp-plan-clocks))))
(defthm m5d-one-layer-clock-count
 (equal (tp-plan-clocks (tp-layer ell pos)) (+ 531104 (* 2432 (nfix pos))))
 :hints (("Goal" :in-theory (enable tp-layer tp-plan-clocks tp-body-clocks))))
(local (defthm m5d-layers-clock-count
 (equal (tp-plan-clocks (tp-layers n pos)) (* (nfix n) (+ 531104 (* 2432 (nfix pos)))))
 :hints (("Goal" :induct (tp-layers n pos) :in-theory (enable tp-layers tp-plan-clocks)))))
(defthm m5d-one-position-clock-count
 (equal (tp-plan-clocks (tp-position pos)) (+ 2656040 (* 12160 (nfix pos))))
 :hints (("Goal" :in-theory (enable tp-position tp-body-clocks tp-plan-clocks))))
(defthm m5d-head-clock-count (equal (tp-plan-clocks (tp-head pos)) 284832)
 :hints (("Goal" :in-theory (enable tp-head tp-body-clocks tp-plan-clocks))))
; The constants come from the actual five-layer fixed-point operation body,
; TP-SLOT and the tied final vocabulary head. For example a fresh 128-token
; run is 439094432 compute clocks. UART TX clocks belong to the service.
(defthm m5d-exact-clock-count-for-any-cached-start
 (implies (and (natp pos) (natp count))
   (equal (tp-plan-clocks (tp-plan pos count))
          (+ 284832 (* 2656040 count) (* 12160 pos count) (* 6080 count (1- count)))))
 :hints (("Goal" :induct (tp-plan pos count) :in-theory (enable tp-plan))))
(defun m5d-slot-for-index (block index)
  (tp-slot (car (nth (mod (nfix index) (max 1 (len (cadr block)))) (cadr block)))))
(defun m5d-index-clocks (block index)
 (let* ((body (cadr block)) (width (max 1 (len body)))
        (full (tp-product (car block))) (q (floor (nfix index) width)) (r (mod (nfix index) width)))
   (+ (* (- full (1+ q)) (tp-body-clocks body)) (tp-body-clocks (nthcdr r body)))))
(defun m5d-clock-budget (cursor)
 (let ((p (car cursor)) (index (nfix (cadr cursor))) (age (nfix (caddr cursor))))
  (if (atom p) 0 (+ (m5d-index-clocks (car p) index) (tp-plan-clocks (cdr p)) (- age)))))
(defun m5d-next-program-cursor (cursor)
 (let* ((p (car cursor)) (n (nfix (cadr cursor))) (age (nfix (caddr cursor))) (b (car p)) (slot (m5d-slot-for-index b n)))
  (cond ((atom p) (list nil 0 0))
        ((< (1+ age) slot) (list p n (1+ age)))
        ((equal (1+ n) (tp-count b)) (list (cdr p) 0 0))
        (t (list p (1+ n) 0)))))
(defun m5d-program-cursor-p (cursor)
 (let ((p (car cursor)) (n (cadr cursor)) (age (caddr cursor)))
  (and (consp p) (m5d-positive-blocks p)
       (natp n) (< n (tp-count (car p))) (natp age) (< age (m5d-slot-for-index (car p) n)))))
(defthm m5d-prefix-entry-has-full-clock-budget
 (equal (m5d-clock-budget (list plan 0 0)) (tp-plan-clocks plan))
 :hints (("Goal" :expand ((tp-plan-clocks plan)) :in-theory (enable m5d-index-clocks))))
(local (defthm m5d-body-suffix-clocks
 (implies (and (natp r) (< r (len body)))
  (equal (tp-body-clocks (nthcdr r body)) (+ (tp-slot (car (nth r body))) (tp-body-clocks (nthcdr (1+ r) body)))))
 :hints (("Goal" :induct (nthcdr r body) :in-theory (enable tp-body-clocks nth nthcdr)))))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (defthm m5d-body-suffix-exhausted
 (implies (and (natp r) (<= (len body) r)) (equal (tp-body-clocks (nthcdr r body)) 0))
 :hints (("Goal" :expand ((tp-body-clocks (nthcdr r body))) :in-theory (disable nthcdr)))))
(local (defthm m5d-division-with-remainder
 (implies (and (natp q) (posp w) (natp r) (< r w))
     (and (equal (floor (+ (* q w) r) w) q) (equal (mod (+ (* q w) r) w) r)))
 :hints (("Goal" :nonlinearp t)) :rule-classes nil))
(local (defthm m5d-next-block-coordinate
 (implies (and (posp w) (natp q) (natp r) (< r w))
  (let* ((n (+ (* q w) r)))
   (and (equal (floor (1+ n) w) (if (equal (1+ r) w) (1+ q) q))
        (equal (mod (1+ n) w) (if (equal (1+ r) w) 0 (1+ r))))))
 :hints (("Goal" :cases ((equal (1+ r) w))
          :use ((:instance m5d-division-with-remainder (q (1+ q)) (r 0))
                (:instance m5d-division-with-remainder (r (1+ r)))) :nonlinearp t))
 :rule-classes nil))
(local (defthm m5d-quotient-times-width-plus-position
  (implies (and (natp n) (posp w)) (equal (+ (* (floor n w) w) (mod n w)) n))
  :hints (("Goal" :in-theory (enable mod))) :rule-classes nil))
(local (defthm m5d-advance-one-cell
 (implies (and (posp reps) (natp n) (< n (* reps (len body))))
  (let* ((w (len body)) (q (floor n w)) (r (mod n w))
         (total (+ (* (- reps (1+ q)) (tp-body-clocks body)) (tp-body-clocks (nthcdr r body))))
         (q1 (floor (1+ n) w)) (r1 (mod (1+ n) w)))
    (equal (- total (tp-slot (car (nth r body))))
           (if (equal (1+ n) (* reps w)) 0
             (+ (* (- reps (1+ q1)) (tp-body-clocks body)) (tp-body-clocks (nthcdr r1 body)))))))
 :hints (("Goal" :use ((:instance m5d-next-block-coordinate (w (len body)) (q (floor n (len body))) (r (mod n (len body))))
               (:instance m5d-quotient-times-width-plus-position (w (len body)))
               (:instance m5d-division-with-remainder (q reps) (w (len body)) (r 0))
               (:instance m5d-body-suffix-clocks (r (mod n (len body)))))
          :cases ((equal (1+ (mod n (len body))) (len body))) :nonlinearp t
          :in-theory (disable m5d-body-suffix-clocks tp-slot) :do-not-induct t))
 :rule-classes nil))
(local (defthm m5d-clock-budget-at-next-instruction
 (implies (and (m5d-positive-blocks p) (consp p) (natp n) (< n (tp-count (car p))))
  (equal (- (m5d-clock-budget (list p n 0)) (m5d-slot-for-index (car p) n))
         (m5d-clock-budget (if (equal (1+ n) (tp-count (car p))) (list (cdr p) 0 0) (list p (1+ n) 0)))))
 :hints (("Goal" :use ((:instance m5d-advance-one-cell (reps (tp-product (caar p))) (body (cadar p))))
          :in-theory (enable m5d-index-clocks m5d-slot-for-index tp-count) :nonlinearp t))))
(defthm m5d-exact-program-clock-decreases-by-one
 (implies (m5d-program-cursor-p (list p n age))
          (equal (m5d-clock-budget (m5d-next-program-cursor (list p n age)))
                 (1- (m5d-clock-budget (list p n age)))))
 :hints (("Goal" :use (m5d-clock-budget-at-next-instruction)
          :in-theory (disable m5d-slot-for-index m5d-index-clocks m5d-clock-budget-at-next-instruction)
          :do-not-induct t)))

