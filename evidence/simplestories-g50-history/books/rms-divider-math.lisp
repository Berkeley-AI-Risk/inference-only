(in-package "ACL2")
(include-book "ssv-spec" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))

; One mathematical digit of the source's unsigned restoring loop.
(defun bd-digit (pair bit d)
  (let* ((q (car pair)) (r (+ (* 2 (cdr pair)) bit)))
    (if (< r d) (cons (* 2 q) r)
      (cons (+ 1 (* 2 q)) (- r d)))))

(defun bd-good-pair (n pair d)
  (and (natp (car pair)) (natp (cdr pair)) (< (cdr pair) d)
       (equal n (+ (* d (car pair)) (cdr pair)))))

(defthm bd-digit-preserves-euclidean-representation
  (implies (and (posp d) (natp n) (bitp bit) (bd-good-pair n pair d))
           (bd-good-pair (+ (* 2 n) bit) (bd-digit pair bit d) d))
  :hints (("Goal" :in-theory (enable bd-good-pair bd-digit bitp)
           :nonlinearp t)) :rule-classes nil)

(defun bd-fold (n d)
  (declare (xargs :measure (nfix n)))
  (if (zp n) (cons 0 0)
    (bd-digit (bd-fold (floor n 2) d) (mod n 2) d)))

(local (defthm bd-split
  (implies (natp n)
           (and (natp (floor n 2)) (bitp (mod n 2))
                (equal (+ (* 2 (floor n 2)) (mod n 2)) n)))
  :hints (("Goal" :in-theory (enable bitp) :cases ((equal (mod n 2) 0))))
  :rule-classes nil))

(defthm bd-fold-has-exact-quotient-and-remainder
  (implies (and (natp n) (posp d))
           (bd-good-pair n (bd-fold n d) d))
  :hints (("Goal" :induct (bd-fold n d)
           :in-theory (e/d (bd-fold) (bd-good-pair bd-digit floor mod)))
          ("Subgoal *1/2"
           :use (bd-split (:instance bd-digit-preserves-euclidean-representation
                         (n (floor n 2)) (pair (bd-fold (floor n 2) d)) (bit (mod n 2))))
           :do-not-induct t)
          ("Subgoal *1/1" :in-theory (enable bd-good-pair)))
  :rule-classes nil)

(local (defthm bd-floor-of-euclidean-sum
  (implies (and (natp q) (natp r) (posp d) (< r d))
           (equal (floor (+ (* d q) r) d) q))
  :hints (("Goal" :use ((:instance floor-x+i*k-i*j (x r) (i d) (k q) (j 1)))
           :in-theory (disable floor-x+i*k-i*j floor) :do-not-induct t)) :rule-classes nil))

(defthm bd-pair-identifies-floor
  (implies (and (natp n) (posp d) (bd-good-pair n pair d))
           (and (equal (car pair) (floor n d))
                (equal (cdr pair) (- n (* d (floor n d))))))
  :hints (("Goal" :use (:instance bd-floor-of-euclidean-sum (q (car pair)) (r (cdr pair)))
           :in-theory (enable bd-good-pair) :do-not-induct t))
  :rule-classes nil)

(defun bd-rounded (pair d negative)
  (let* ((q (car pair)) (twice (* 2 (cdr pair)))
         (v (if (or (> twice d) (and (equal twice d) (oddp q))) (+ 1 q) q)))
    (if negative (- v) v)))

(defthm bd-exact-pair-rounds-as-the-approved-model
  (implies (and (integerp n) (posp d) (bd-good-pair (abs n) pair d))
           (equal (bd-rounded pair d (< n 0)) (ssv-rne-div n d)))
  :hints (("Goal" :use (:instance bd-pair-identifies-floor (n (abs n)))
           :in-theory (e/d (bd-rounded ssv-rne-div) (bd-good-pair floor oddp))
           :do-not-induct t)) :rule-classes nil)

(local (defthm bd-abs-is-natural (implies (integerp n) (natp (abs n))) :hints (("Goal" :in-theory (enable abs)))))

(defthm bd-restoring-digits-and-sign-give-model-rne
  (implies (and (integerp n) (posp d))
           (equal (bd-rounded (bd-fold (abs n) d) d (< n 0)) (ssv-rne-div n d)))
  :hints (("Goal" :use ((:instance bd-fold-has-exact-quotient-and-remainder (n (abs n)))
                         (:instance bd-exact-pair-rounds-as-the-approved-model (pair (bd-fold (abs n) d))))
           :in-theory (disable bd-rounded bd-fold bd-good-pair ssv-rne-div abs)
           :do-not-induct t)) :rule-classes nil)
