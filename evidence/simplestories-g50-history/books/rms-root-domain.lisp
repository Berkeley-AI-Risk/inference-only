(in-package "ACL2")
(include-book "ssv-spec" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))

(defun cr-frame-mantissas-p (xs)
  (if (consp xs)
      (and (signed-byte-p 16 (car xs)) (cr-frame-mantissas-p (cdr xs)))
    (equal xs nil)))

(local (defthm cr-one-square-bound
 (implies (signed-byte-p 16 x)
          (and (natp (* x x)) (<= (* x x) 1073741824)))
 :hints (("Goal" :nonlinearp t)) :rule-classes nil))

(defthm cr-frame-squares-bound
 (implies (cr-frame-mantissas-p xs)
          (and (natp (ssv-sum-squares xs))
               (<= (ssv-sum-squares xs) (* 1073741824 (len xs)))))
 :hints (("Goal" :induct (cr-frame-mantissas-p xs))
         ("Subgoal *1/1" :use (:instance cr-one-square-bound (x (car xs)))))
 :rule-classes nil)

(local (defthm cr-rounded-mean-bound
 (implies (and (natp total) (< total 549755813888))
          (and (natp (ssv-rne-div total 256))
               (<= (ssv-rne-div total 256) 2147483648)))
 :hints (("Goal" :in-theory (enable ssv-rne-div))) :rule-classes nil))

(defun cr-epsilon (e)
 (let ((shift (- -20 (* 2 e))))
   (if (< shift 0) (ssv-rne-shift 1 (- shift)) (expt 2 shift))))
(defun cr-legal-epsilon (e)
 (and (natp (cr-epsilon e)) (<= (cr-epsilon e) 17592186044416)))
(defun cr-eps-through (hi)
 (declare (xargs :measure (nfix (+ 33 (ifix hi)))))
 (if (and (integerp hi) (<= -32 hi))
     (and (cr-legal-epsilon hi) (cr-eps-through (1- hi)))
   t))
(local (defthm cr-eps-below-tested
 (implies (and (cr-eps-through hi) (integerp hi) (integerp e)
               (<= -32 e) (<= e hi))
          (cr-legal-epsilon e))
 :hints (("Goal" :induct (cr-eps-through hi) :in-theory (disable cr-legal-epsilon)))))
(local (defthm cr-eps-64-ok (cr-eps-through 31) :rule-classes nil))
(local (defthm cr-exponent-epsilon-bound
 (implies (and (integerp e) (<= -32 e) (<= e 31))
          (and (natp (cr-epsilon e)) (<= (cr-epsilon e) 17592186044416)))
 :hints (("Goal" :use ((:instance cr-eps-below-tested (hi 31)) cr-eps-64-ok)
          :in-theory (e/d (cr-legal-epsilon) (cr-eps-through cr-eps-below-tested cr-epsilon))))
 :rule-classes nil))

(defthm cr-legal-rms-frame-reaches-45-bit-domain
 (implies (and (cr-frame-mantissas-p xs) (equal (len xs) 256)
               (integerp e) (<= -32 e) (<= e 31))
          (and (posp (ssv-rms-radicand (cons e xs)))
               (unsigned-byte-p 45 (ssv-rms-radicand (cons e xs)))))
 :hints (("Goal" :use (cr-frame-squares-bound
                       (:instance cr-rounded-mean-bound (total (ssv-sum-squares xs)))
                       cr-exponent-epsilon-bound)
          :in-theory (e/d (ssv-rms-radicand cr-epsilon unsigned-byte-p)
                          (cr-frame-mantissas-p ssv-sum-squares ssv-rne-div ssv-rne-shift expt))
          :do-not-induct t))
 :rule-classes nil)
