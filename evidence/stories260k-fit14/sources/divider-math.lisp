(in-package "SV")
(include-book "divider-digit" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "round-remainder" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defun s14-div-correct-p (prefix q r d)
  (and (natp q) (natp r) (< r d) (equal (+ (* d q) r) prefix)))
(local (defthm s14-div-place-preserves-quotient
  (implies (and (posp d) (s14-div-correct-p x q r d) (bitp digit))
    (let ((pair (s14-div-place q r digit d)))
      (s14-div-correct-p (+ (* 2 x) digit) (car pair) (cadr pair) d)))
  :hints (("Goal" :in-theory (enable s14-div-correct-p s14-div-place bitp)
           :nonlinearp t :do-not-induct t))
  :rule-classes nil))
(defun s14-div-invariant (i m d ds)
  (b* (((list shift q r) ds))
    (and (equal shift (s14-div-shift i m)) (s14-div-correct-p (s14-div-prefix i m) q r d)
         (unsigned-byte-p i q) (unsigned-byte-p 64 r))))
(local (defthm s14-div-push-uses-three-fields
 (equal (s14-div-push d (list (car ds) (cadr ds) (caddr ds))) (s14-div-push d ds))
 :hints (("Goal" :in-theory (e/d (s14-div-push) (acl2::rmq-div-step ash loghead))))))
(local (defthm s14-first-three-div-fields
 (and (equal (nth 0 ds) (car ds)) (equal (nth 1 ds) (cadr ds)) (equal (nth 2 ds) (caddr ds)))
 :hints (("Goal" :in-theory (enable nth)))))
(local (defthm s14-div-invariant-step
 (implies (and (natp i) (< i 64) (unsigned-byte-p 64 m) (unsigned-byte-p 64 d)
               (posp d) (s14-div-invariant i m d ds))
          (s14-div-invariant (+ 1 i) m d (s14-div-push d ds)))
 :hints (("Goal"
   :use ((:instance s14-div-generic-digit (magnitude m) (q (cadr ds)) (r (caddr ds)))
         (:instance s14-div-place-preserves-quotient (x (s14-div-prefix i m))
                    (q (cadr ds)) (r (caddr ds)) (digit (logtail 63 (car ds)))))
   :in-theory (e/d (s14-div-invariant s14-div-digit-corresponds s14-first-three-div-fields
                    s14-div-correct-p)
      ((acl2::tau-system) nth s14-div-push s14-div-place s14-div-prefix s14-div-shift
       unsigned-byte-p logtail))
   :do-not-induct t))
 :rule-classes nil))
(defthm s14-div-invariant-at-every-digit
 (implies (and (natp i) (<= i 64) (unsigned-byte-p 64 m) (unsigned-byte-p 64 d) (posp d))
          (s14-div-invariant i m d (s14-div-digits i m d)))
 :hints (("Goal" :induct (s14-div-digits i m d)
           :in-theory (e/d (s14-div-digits) (s14-div-invariant s14-div-push unsigned-byte-p)))
         ("Subgoal *1/2" :use ((:instance s14-div-invariant-step (i (1- i))
                              (ds (s14-div-digits (1- i) m d)))))
         ("Subgoal *1/1" :in-theory (enable s14-div-invariant s14-div-shift s14-div-prefix
                                   s14-div-correct-p unsigned-byte-p integer-range-p)))
 :rule-classes nil)
(local (defthm s14-ash-one-is-double
 (implies (integerp r) (equal (ash r 1) (* 2 r)))
 :hints (("Goal" :in-theory (enable ash floor)))))
(local (defthm s14-quotient-low-bit-is-odd
 (implies (integerp q) (equal (logbitp 0 q) (oddp q)))
 :hints (("Goal" :in-theory (enable logbitp oddp evenp floor)))))
(local (defthm s14-div-rounded-is-the-reference-magnitude
 (implies (and (unsigned-byte-p 64 q) (unsigned-byte-p 64 r) (unsigned-byte-p 64 d))
  (equal (acl2::rmq-div-rounded d r q) (loghead 64 (acl2::s14-rounded-magnitude q r d))))
 :hints (("Goal" :in-theory (e/d (acl2::rmq-div-rounded acl2::s14-rounded-magnitude) (logbitp oddp evenp ash)) :do-not-induct t))))
(local (defthm s14-round-stays-within-magnitude
 (implies (and (posp d) (natp q) (natp r) (< r d))
          (let ((v (acl2::s14-rounded-magnitude q r d)))
            (and (natp v) (<= v (+ (* d q) r)))))
 :hints (("Goal" :in-theory (enable acl2::s14-rounded-magnitude) :nonlinearp t))
 :rule-classes nil))
(defun s14-div-result-word (x d)
 (b* ((sign (logext 64 x))
      ((list & q r) (s14-div-digits 64 (abs sign) d))
      (rounded (acl2::rmq-div-rounded d r q)))
   (if (< sign 0) (loghead 64 (- rounded)) rounded)))
(local (defthmd s14-div-magnitude-is-64-bits
 (implies (unsigned-byte-p 64 x) (unsigned-byte-p 64 (abs (logext 64 x))))
 :hints (("Goal" :in-theory (e/d (unsigned-byte-p signed-byte-p integer-range-p abs) (logext))
          :use ((:instance bitops::signed-byte-p-of-logext (size 64) (i x) (size1 64)))))
))
(local (defthmd s14-signed-rounded-word-is-exact
  (implies (and (signed-byte-p 64 n) (natp v) (<= v (abs n)))
    (equal (logext 64 (if (< n 0) (loghead 64 (- (loghead 64 v))) (loghead 64 v)))
           (if (< n 0) (- v) v)))
  :hints (("Goal" :cases ((< n 0))
    :use ((:instance acl2::loghead-identity (size 64) (i v))
          (:instance acl2::logext-identity (size 64) (i (- v)))
          (:instance acl2::logext-identity (size 64) (i v)))
    :in-theory (e/d (signed-byte-p unsigned-byte-p integer-range-p abs)
                      (logext loghead))
    :do-not-induct t))))
(local (defthmd s14-negate-euclidean-sum
 (implies (and (integerp n) (equal (+ r (* d q)) (- n)))
          (equal (+ (- r) (- (* d q))) n))
 :hints (("Goal" :nonlinearp t))))
(local (defthmd s14-div-euclidean-rne-on-physical-words
 (implies (and (signed-byte-p 64 n) (posp d) (unsigned-byte-p 64 d)
               (unsigned-byte-p 64 q) (unsigned-byte-p 64 r)
               (s14-div-correct-p (abs n) q r d))
  (let ((v (acl2::rmq-div-rounded d r q)))
    (equal (logext 64 (if (< n 0) (loghead 64 (- v)) v)) (round n d))))
 :hints (("Goal" :cases ((< n 0))
  :use (s14-negate-euclidean-sum (:instance s14-signed-rounded-word-is-exact (v (acl2::s14-rounded-magnitude q r d)))
        (:instance s14-round-stays-within-magnitude)
        (:instance s14-div-rounded-is-the-reference-magnitude)
        (:instance acl2::s14-reference-round-on-quotient-and-remainder
                     (acl2::q q) (acl2::r r) (acl2::d d) (acl2::neg (< n 0))))
  :in-theory (e/d (s14-div-correct-p abs)
                  (round loghead logext acl2::rmq-div-rounded acl2::s14-rounded-magnitude))
  :do-not-induct t))))
(defthm s14-divider-64-digits-equal-the-pilot-reference
 (implies (and (unsigned-byte-p 64 x) (unsigned-byte-p 64 d) (posp d))
   (equal (logext 64 (s14-div-result-word x d))
          (acl2::tp-value :div (list (list :immediate (logext 64 x)) (list :immediate d)))))
 :hints (("Goal"
  :use ((:instance s14-div-invariant-at-every-digit (i 64) (m (abs (logext 64 x))))
        s14-div-magnitude-is-64-bits
        (:instance s14-div-euclidean-rne-on-physical-words
          (n (logext 64 x)) (q (cadr (s14-div-digits 64 (abs (logext 64 x)) d)))
          (r (caddr (s14-div-digits 64 (abs (logext 64 x)) d)))))
  :in-theory (e/d (acl2::tp-value s14-div-result-word s14-div-invariant s14-div-prefix)
                  (acl2::rmq-div-rounded acl2::s14-rounded-magnitude round unsigned-byte-p
                   s14-div-correct-p loghead logext s14-div-digits))
  :do-not-induct t))
 :rule-classes nil)
