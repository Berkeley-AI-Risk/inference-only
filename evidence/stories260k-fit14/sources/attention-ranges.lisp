(in-package "ACL2")
(include-book "model-ranges" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))

(local (defthmd s14-ceiling-is-negative-floor
 (implies (rationalp x) (equal (ceiling x 1) (- (floor (- x) 1))))
 :hints (("Goal" :in-theory (enable ceiling floor)))))
(local (defthmd s14-ratio-bounds
 (implies (and (rationalp x) (rationalp d) (< 0 d) (rationalp lo) (rationalp hi)
               (<= (* lo d) x) (<= x (* hi d)))
          (and (<= lo (* x (/ d))) (<= (* x (/ d)) hi)))
 :hints (("Goal" :nonlinearp t))))
(local (defthmd s14-round-integral-endpoints
 (implies (and (integerp lo) (integerp hi) (rationalp z) (<= lo z) (<= z hi))
          (and (<= lo (round z 1)) (<= (round z 1) hi)))
 :hints (("Goal" :cases ((integerp z) (< z 0))
    :use ((:instance floor-bounded-by-/ (x z) (y 1))
          (:instance floor-bounded-by-/ (x (- z)) (y 1))
          (:instance s14-ceiling-is-negative-floor (x z)))
    :in-theory (e/d (round) (floor ceiling floor-bounded-by-/))
    :do-not-induct t))))
(defthmd s14-rounded-ratio-preserves-integer-endpoints
 (implies (and (integerp lo) (integerp hi) (integerp x) (posp d)
               (<= (* lo d) x) (<= x (* hi d)))
          (s14-integer-between (s14-m1-op :div x d 0) lo hi))
 :hints (("Goal" :use ((:instance s14-ratio-bounds)
                       (:instance s14-round-integral-endpoints (z (* x (/ d)))))
          :in-theory (e/d (s14-integer-between s14-m1-op tp-value round) (floor ceiling))
          :nonlinearp t :do-not-induct t)))
(defun s14-attention-inputsp (pairs)
 (if (endp pairs) t
     (and (s14-probability-p (caar pairs)) (signed-byte-p 16 (cadar pairs))
          (s14-attention-inputsp (cdr pairs)))))
(defun s14-probability-scan (pairs total)
 (if (endp pairs) total
   (s14-probability-scan (cdr pairs) (s14-m1-op :add total (caar pairs) 0))))
(defun s14-weighted-steps (pairs total acc)
 (if (endp pairs) (list total acc)
   (s14-weighted-steps (cdr pairs) (s14-m1-op :add total (caar pairs) 0)
                        (s14-m1-op :mac acc (caar pairs) (cadar pairs)))))
(defthmd s14-reusing-the-same-probabilities-matches-both-m1-scans
 (equal (s14-weighted-steps pairs total acc)
        (list (s14-probability-scan pairs total) (s14-dot-scan pairs acc)))
 :hints (("Goal" :induct (s14-weighted-steps pairs total acc)
          :in-theory (e/d (s14-dot-scan s14-probability-scan s14-weighted-steps) (s14-m1-op)))))
(defun s14-weighted-range-p (total acc)
 (and (natp total) (s14-integer-between acc (* -32768 total) (* 32767 total))))
(local (defthmd s14-weighted-one-step
 (implies (and (s14-weighted-range-p total acc) (s14-probability-p p) (signed-byte-p 16 v))
          (s14-weighted-range-p (s14-m1-op :add total p 0) (s14-m1-op :mac acc p v)))
 :hints (("Goal" :in-theory (enable s14-weighted-range-p s14-integer-between s14-probability-p
                 s14-m1-op tp-value signed-byte-p integer-range-p)
          :nonlinearp t :do-not-induct t))))
(defthmd s14-weighted-suffix-and-sum
 (implies (and (s14-attention-inputsp pairs) (s14-weighted-range-p total acc))
   (let* ((res (s14-weighted-steps pairs total acc)) (sum (car res)) (att (cadr res)))
     (and (s14-weighted-range-p sum att)
          (s14-integer-between sum (+ total (len pairs)) (+ total (* 1073741824 (len pairs)))))))
 :hints (("Goal" :induct (s14-weighted-steps pairs total acc)
   :in-theory (e/d (s14-weighted-steps s14-attention-inputsp s14-integer-between)
                   (s14-weighted-range-p s14-m1-op s14-probability-p signed-byte-p)))
         ("Subgoal *1/2" :expand (s14-weighted-steps pairs total acc)
          :use ((:instance s14-weighted-one-step (p (caar pairs)) (v (cadar pairs))))
          :in-theory (e/d (s14-m1-op tp-value s14-attention-inputsp s14-probability-p s14-integer-between)
                          (s14-weighted-steps s14-weighted-range-p signed-byte-p floor)) :do-not-induct t)
         ("Subgoal *1/1" :in-theory (enable s14-weighted-range-p s14-integer-between s14-weighted-steps))))
(local (defthm s14-weighted-projection
 (and (equal (car (s14-weighted-steps pairs total acc)) (s14-probability-scan pairs total))
      (equal (cadr (s14-weighted-steps pairs total acc)) (s14-dot-scan pairs acc)))
 :hints (("Goal" :use (s14-reusing-the-same-probabilities-matches-both-m1-scans)
   :in-theory (union-theories '(car-cons cdr-cons) (theory 'minimal-theory))))))

(local (defthm s14-consp-length-positive
 (implies (consp x) (< 0 (len x))) :rule-classes :linear))
(defthm s14-m1-attention-prefix-and-normalized-coordinate-fit
 (implies (and (consp pairs) (s14-attention-inputsp pairs) (<= (len pairs) 128))
    (let ((sum (s14-probability-scan pairs 0)) (att (s14-dot-scan pairs 0)))
       (and (posp sum) (s14-integer-between sum 1 137438953472) (signed-byte-p 40 sum)
            (signed-byte-p 56 att) (signed-byte-p 64 att)
            (signed-byte-p 16 (s14-m1-op :div att sum 0)))))
 :hints (("Goal"
  :use ((:instance s14-weighted-suffix-and-sum (total 0) (acc 0))
        (:instance s14-rounded-ratio-preserves-integer-endpoints
             (x (s14-dot-scan pairs 0)) (d (s14-probability-scan pairs 0)) (lo -32768) (hi 32767)))
  :in-theory (e/d (s14-weighted-range-p s14-integer-between signed-byte-p integer-range-p posp)
                  (s14-probability-scan s14-weighted-steps s14-dot-scan s14-attention-inputsp s14-m1-op))
  :do-not-induct t)) :rule-classes nil)
(defthm s14-m1-score-scale-and-max-minus-score-fit
 (implies (and (s14-mag-at-most score 8589934592) (s14-mag-at-most max-score 11863040))
   (let* ((product (s14-m1-op :mul score 11585 0)) (scaled (s14-m1-op :div product 8388608 0))
          (delta (s14-m1-op :sub max-score scaled 0)))
    (and (s14-mag-at-most scaled 11863040) (signed-byte-p 40 scaled)
         (signed-byte-p 26 delta) (signed-byte-p 48 product))))
 :hints (("Goal"
  :use ((:instance s14-rounded-ratio-preserves-integer-endpoints
        (x (* score 11585)) (d 8388608) (lo -11863040) (hi 11863040)))
  :in-theory (e/d (s14-mag-at-most s14-integer-between s14-m1-op tp-value signed-byte-p integer-range-p)
                  (round))
  :do-not-induct t)) :rule-classes nil)
