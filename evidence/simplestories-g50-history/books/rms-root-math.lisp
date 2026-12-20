(in-package "ACL2")
(include-book "rms-root-library" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "rms-root-spec-properties" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun croot-push (pair digit)
  (let* ((root (car pair))
         (rem0 (+ (* 4 (cdr pair)) digit)))
   (if (<= rem0 (* 4 root))
       (cons (* 2 root) rem0)
     (cons (+ 1 (* 2 root)) (- rem0 (+ 1 (* 4 root)))))))

(defun croot-fold (digits x)
 (if (zp digits) (cons 0 0)
   (croot-push (croot-fold (1- digits) (logtail 2 x))
               (loghead 2 x))))

(defun croot-library-pair (x)
  (mv-let (r rest) (bitops::int-sqrt/rem x) (cons r rest)))

(defthm croot-zero-library
 (equal (croot-library-pair 0) (cons 0 0))
 :hints (("Goal" :in-theory (enable croot-library-pair bitops::int-sqrt/rem))))

(defthm croot-zero-fold
 (equal (croot-fold digits 0) (cons 0 0))
 :hints (("Goal" :induct (croot-fold digits 0))))

(defthm croot-append-digit-agrees
 (implies (posp x)
          (equal (croot-push (croot-library-pair (logtail 2 x)) (loghead 2 x))
                 (croot-library-pair x)))
 :hints (("Goal" :expand ((bitops::int-sqrt/rem x))
          :in-theory '(croot-push croot-library-pair posp zp mv-nth car-cons cdr-cons)
          :do-not-induct t)))

(defthm croot-append-nonnegative
 (implies (natp x)
          (equal (croot-push (croot-library-pair (logtail 2 x)) (loghead 2 x))
                 (croot-library-pair x)))
 :hints (("Goal" :cases ((equal x 0))
          :use croot-append-digit-agrees
          :in-theory (disable croot-library-pair croot-push croot-append-digit-agrees))))

(defthm croot-unsigned-natural
 (implies (unsigned-byte-p bits x) (natp x))
 :rule-classes :forward-chaining)

(defthm croot-fold-is-the-library-pair
 (implies (and (natp digits) (unsigned-byte-p (* 2 digits) x))
          (equal (croot-fold digits x) (croot-library-pair x)))
 :hints (("Goal" :induct (croot-fold digits x)
          :in-theory (e/d (croot-fold) (croot-push croot-library-pair unsigned-byte-p)))))

(local (defthm croot-square-separation
 (implies (and (natp a) (natp b) (< a b))
          (<= (* (+ 1 a) (+ 1 a)) (* b b)))
 :hints (("Goal" :nonlinearp t))
 :rule-classes nil))

(local (defthm croot-floor-is-unique
 (implies (and (natp a) (natp b)
               (<= (* a a) n) (< n (* (+ 1 a) (+ 1 a)))
               (<= (* b b) n) (< n (* (+ 1 b) (+ 1 b))))
          (equal a b))
 :hints (("Goal" :cases ((< a b) (< b a))
          :use (croot-square-separation (:instance croot-square-separation (a b) (b a)))
          :do-not-induct t))
 :rule-classes nil))

(defthm croot-library-is-model-root
 (implies (natp x)
          (equal (car (croot-library-pair x)) (ssv-isqrt x)))
 :hints (("Goal" :use (bitops::int-sqrt-bounds
                       (:instance ssv-isqrt-is-the-floor-square-root (n x))
                       (:instance croot-floor-is-unique (a (bitops::int-sqrt x)) (b (ssv-isqrt x)) (n x)))
          :in-theory (e/d (croot-library-pair)
                          (bitops::int-sqrt bitops::int-sqrt/rem ssv-isqrt))
          :do-not-induct t)) :rule-classes nil)

(defthm croot-23-digits-is-model-root
 (implies (unsigned-byte-p 45 x)
          (equal (car (croot-fold 23 x)) (ssv-isqrt x)))
 :hints (("Goal" :use (croot-library-is-model-root
                       (:instance croot-fold-is-the-library-pair (digits 23)))
          :in-theory (disable croot-library-pair croot-fold ssv-isqrt croot-fold-is-the-library-pair)
          :do-not-induct t)) :rule-classes nil)
