(in-package "SV")

(include-book "ssv-spec" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "ihs/basic-definitions" :dir :system :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

; A row uses one signed W10 and one signed A16 per admitted column.
; The bounds include all bit patterns. Descriptor and reserved-code checks
; are separate from the arithmetic width argument.
(local (defthm fq468-projection-weight-fits-w10
  (signed-byte-p 10 (acl2::ssv-w10 stripe row))
  :hints (("Goal" :in-theory (e/d (acl2::ssv-w10 acl2::ssv-signed acl2::ssv-bits
                                   signed-byte-p unsigned-byte-p acl2::integer-range-p)
                                  (bitops::unsigned-byte-p-of-loghead))
           :use ((:instance bitops::unsigned-byte-p-of-loghead
                   (acl2::size1 10) (acl2::size 10) (acl2::i (ash stripe (- (* 10 row))))))))))

(local (defthm fq468-projection-weight-is-an-integer
  (integerp (acl2::ssv-w10 stripe row))
  :hints (("Goal" :use fq468-projection-weight-fits-w10
           :in-theory (e/d (signed-byte-p acl2::integer-range-p)
                            (fq468-projection-weight-fits-w10 acl2::ssv-w10))))
  :rule-classes :type-prescription))

(local (defthm fq468-projection-product-bound
  (implies (and (signed-byte-p 16 x) (signed-byte-p 10 w))
           (and (<= (- (expt 2 24)) (* x w)) (<= (* x w) (expt 2 24))))
  :hints (("Goal" :in-theory (enable signed-byte-p acl2::integer-range-p)
           :nonlinearp t))
  :rule-classes :linear))

(defthm fq468-projection-product-fits-the-tile-register
  (implies (signed-byte-p 16 x)
           (signed-byte-p 26 (* x (acl2::ssv-w10 stripe row))))
  :hints (("Goal" :in-theory (e/d (signed-byte-p acl2::integer-range-p) (acl2::ssv-w10))
           :use ((:instance fq468-projection-product-bound (w (acl2::ssv-w10 stripe row))))))
  :rule-classes nil)

(defund fq468-projection-prefix-bound (used sum)
  (and (integerp sum) (natp used)
       (<= (* (- (expt 2 24)) used) sum)
       (<= sum (* (expt 2 24) used))))

(local (defthm fq468-projection-prefix-count-and-sum-are-integers
  (implies (fq468-projection-prefix-bound used sum)
           (and (natp used) (integerp sum)))
  :hints (("Goal" :in-theory (enable fq468-projection-prefix-bound)))
  :rule-classes :forward-chaining))

(local (defthm fq468-projection-column-keeps-the-prefix-in-range
  (implies (and (fq468-projection-prefix-bound used sum)
                (signed-byte-p 16 x) (< used 256))
           (let ((next (+ sum (* x (acl2::ssv-w10 stripe row)))))
             (and (signed-byte-p 35 next)
                  (fq468-projection-prefix-bound (+ 1 used) next))))
  :hints (("Goal" :in-theory (e/d (fq468-projection-prefix-bound signed-byte-p acl2::integer-range-p)
                                  (acl2::ssv-w10))
           :use ((:instance fq468-projection-product-bound (w (acl2::ssv-w10 stripe row))))))
  :rule-classes nil))

(defun fq468-projection-a16-list-p (xs)
  (if (atom xs)
      (null xs)
    (and (signed-byte-p 16 (car xs)) (fq468-projection-a16-list-p (cdr xs)))))

(defund fq468-projection-column-commit (x stripe row previous first)
  (logext 35 (+ (if first 0 previous) (* x (acl2::ssv-w10 stripe row)))))

(defun fq468-projection-commit-row (xs stripes row previous first)
  (if (endp xs)
      previous
    (fq468-projection-commit-row (cdr xs) (cdr stripes) row
      (fq468-projection-column-commit (car xs) (car stripes) row previous first) nil)))

(local (defun fq468-projection-commit-row-induct (xs stripes row previous used)
  (if (endp xs)
      (list stripes row previous used)
    (fq468-projection-commit-row-induct (cdr xs) (cdr stripes) row
      (fq468-projection-column-commit (car xs) (car stripes) row previous nil) (+ 1 used)))))

(local (defthm fq468-projection-commit-row-preserves-the-unbounded-sum
  (implies (and (fq468-projection-prefix-bound used previous)
                (fq468-projection-a16-list-p xs) (<= (+ used (len xs)) 256))
           (and (equal (fq468-projection-commit-row xs stripes row previous nil)
                       (+ previous (acl2::ssv-dot xs stripes row)))
                (fq468-projection-prefix-bound (+ used (len xs))
                  (fq468-projection-commit-row xs stripes row previous nil))))
  :hints (("Goal" :induct (fq468-projection-commit-row-induct xs stripes row previous used)
           :in-theory (e/d (fq468-projection-commit-row fq468-projection-a16-list-p acl2::ssv-dot)
                            (fq468-projection-column-commit fq468-projection-prefix-bound acl2::ssv-w10))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use ((:instance fq468-projection-column-keeps-the-prefix-in-range
                                  (sum previous) (x (car xs)) (stripe (car stripes))))
           :in-theory (e/d (fq468-projection-column-commit acl2::logext-identity)
                            (logext signed-byte-p acl2::ssv-w10))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-projection-first-to-last-commits-equal-the-model-dot
  (implies (and (consp xs) (fq468-projection-a16-list-p xs) (<= (len xs) 256))
           (and (equal (fq468-projection-commit-row xs stripes row stale t)
                       (acl2::ssv-dot xs stripes row))
                (fq468-projection-prefix-bound (len xs) (acl2::ssv-dot xs stripes row))))
  :hints (("Goal"
           :use ((:instance fq468-projection-commit-row-preserves-the-unbounded-sum
                   (used 0) (previous 0)))
           :expand ((fq468-projection-commit-row xs stripes row stale t)
                    (fq468-projection-commit-row xs stripes row 0 nil))
           :in-theory (e/d (fq468-projection-column-commit fq468-projection-prefix-bound)
                            (fq468-projection-commit-row logext acl2::ssv-dot acl2::ssv-w10))
           :do-not-induct t))
  :rule-classes nil)

; The postscale engine multiplies the zero-extended low 25 bits and the
; sign-extended high 10 bits separately, then shifts the high product by 25.
(defund fq468-projection-postscale (dot multiplier)
  (let* ((low (loghead 25 dot))
         (high (logext 10 (logtail 25 dot)))
         (lo-product (loghead 48 (* low multiplier)))
         (hi-product (logext 48 (* high multiplier))))
    (logext 50 (+ lo-product (* (expt 2 25) hi-product)))))

(local (defthm fq468-projection-postscale-pieces-recover-the-dot
  (implies (signed-byte-p 35 dot)
           (equal (+ (loghead 25 dot) (* (expt 2 25) (logext 10 (logtail 25 dot)))) dot))
  :hints (("Goal" :in-theory (e/d (logapp acl2::logext-identity)
                                  (loghead logtail logext bitops::logapp-of-logtail))
           :use ((:instance bitops::logapp-of-logtail (acl2::n 25) (acl2::x dot)))))
  :rule-classes nil))

(local (defthm fq468-projection-postscale-product-fits
  (implies (and (fq468-projection-prefix-bound 256 dot) (unsigned-byte-p 16 multiplier))
           (signed-byte-p 50 (* dot multiplier)))
  :hints (("Goal" :nonlinearp t
           :in-theory (enable fq468-projection-prefix-bound signed-byte-p unsigned-byte-p acl2::integer-range-p)))
  :rule-classes nil))

(local (defthm fq468-projection-postscale-dsp-outputs-fit
  (implies (unsigned-byte-p 16 multiplier)
           (and (unsigned-byte-p 48 (* multiplier (loghead 25 dot)))
                (signed-byte-p 48 (* multiplier (logext 10 (logtail 25 dot))))))
  :hints (("Goal"
           :use ((:instance bitops::unsigned-byte-p-of-loghead (acl2::size 25) (acl2::size1 25) (acl2::i dot))
                 (:instance bitops::signed-byte-p-of-logext
                    (acl2::size 10) (acl2::size1 10) (acl2::i (logtail 25 dot))))
           :in-theory (e/d (signed-byte-p unsigned-byte-p acl2::integer-range-p)
                            (bitops::unsigned-byte-p-of-loghead bitops::signed-byte-p-of-logext
                             loghead logtail logext))
           :nonlinearp t))
  :rule-classes nil))

(defthm fq468-projection-postscale-is-the-exact-model-product
  (implies (and (fq468-projection-prefix-bound 256 dot) (unsigned-byte-p 16 multiplier))
           (equal (fq468-projection-postscale dot multiplier) (* dot multiplier)))
  :hints (("Goal"
           :use (fq468-projection-postscale-product-fits fq468-projection-postscale-dsp-outputs-fit
                 (:instance fq468-projection-postscale-pieces-recover-the-dot))
           :in-theory (e/d (fq468-projection-postscale fq468-projection-prefix-bound
                            signed-byte-p acl2::integer-range-p acl2::logext-identity acl2::loghead-identity)
                           (loghead logtail logext))
           :nonlinearp t
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-projection-model-multiplier-is-u16
  (unsigned-byte-p 16 (acl2::ssv-meta-multiplier meta row))
  :hints (("Goal" :in-theory (enable acl2::ssv-meta-multiplier acl2::ssv-bits)))))

(local (defun fq468-projection-group-row-induct (rank start)
  (if (zp rank) start (fq468-projection-group-row-induct (1- rank) (+ 1 start)))))

(local (defthm fq468-projection-model-group-record-at-rank
  (let ((row (+ start rank)))
    (implies (and (natp start) (natp rank) (< row 64))
             (and (equal (nth rank (acl2::ssv-group-values xs stripes meta start))
                         (* (acl2::ssv-dot xs stripes row) (acl2::ssv-meta-multiplier meta row)))
                  (equal (nth rank (acl2::ssv-group-exponents input-exp meta start))
                         (+ input-exp (acl2::ssv-meta-exponent meta row) -15)))))
  :hints (("Goal"
           :induct (fq468-projection-group-row-induct rank start)
           :in-theory (e/d (acl2::ssv-group-values acl2::ssv-group-exponents nth)
                            (acl2::ssv-dot acl2::ssv-meta-multiplier acl2::ssv-meta-exponent))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil))

(defthm fq468-projection-full-row-commits-and-scale-supply-the-model-raw-record
  (let* ((multiplier (acl2::ssv-meta-multiplier meta row))
         (source-exp (+ input-exp (acl2::ssv-meta-exponent meta row) -15))
         (committed (fq468-projection-commit-row xs stripes row stale t)))
    (implies (and (equal (len xs) 256) (fq468-projection-a16-list-p xs)
                  (unsigned-byte-p 6 row) (signed-byte-p 8 source-exp))
             (equal (cons (fq468-projection-postscale committed multiplier) (logext 8 source-exp))
                    (cons (nth row (acl2::ssv-group-values xs stripes meta 0))
                          (nth row (acl2::ssv-group-exponents input-exp meta 0))))))
  :hints (("Goal"
           :use (fq468-projection-first-to-last-commits-equal-the-model-dot
                 (:instance fq468-projection-postscale-is-the-exact-model-product
                   (dot (acl2::ssv-dot xs stripes row)) (multiplier (acl2::ssv-meta-multiplier meta row)))
                 (:instance fq468-projection-model-group-record-at-rank (rank row) (start 0)))
           :in-theory (e/d (unsigned-byte-p acl2::integer-range-p acl2::logext-identity)
                            (fq468-projection-postscale fq468-projection-commit-row logext
                             acl2::ssv-dot acl2::ssv-meta-multiplier acl2::ssv-meta-exponent
                             acl2::ssv-group-values acl2::ssv-group-exponents nth))
           :do-not-induct t))
  :rule-classes nil)
