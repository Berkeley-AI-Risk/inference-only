(in-package "SV")
(include-book "source-pre-head-saved-product"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund s03-wide-reference-operands-fit-p (op a b c)
  (case op
    (5 (and (signed-byte-p 47 a) (signed-byte-p 33 b)))
    ((6 7) (and (signed-byte-p 64 a) (signed-byte-p 47 b) (signed-byte-p 33 c)))
    (otherwise nil)))

(local (defthmd s03-a-fitting-wide-product-recovers-the-reference-operands-from-the-latched-slices
  (and (implies (signed-byte-p 47 x) (equal (logext 47 (loghead 47 x)) x))
       (implies (signed-byte-p 33 y) (equal (logext 33 (loghead 33 y)) y))
       (equal (loghead 47 (loghead 64 x)) (loghead 47 x))
       (equal (loghead 33 (loghead 64 y)) (loghead 33 y)))
  :hints (("Goal" :in-theory (enable bitops::loghead-of-loghead-2)))))

(local (defthmd s03-negating-a-saved-product-is-the-same-modulo-the-word-width
  (implies (integerp p) (equal (loghead 64 (- (loghead 64 p))) (loghead 64 (- p))))
  :hints (("Goal"
           :do-not '(preprocess)
           :use ((:instance bitops::loghead-of-*-of-loghead-same (n 64) (x -1) (y p))
                 (:instance bitops::loghead-of-*-of-loghead-same (n 64) (x -1) (y (loghead 64 p))))
           :in-theory (enable bitops::loghead-of-loghead-2)))))

(local (defthmd s03-the-accumulator-implements-signed-addition-and-subtraction-modulo-the-word-width
  (implies (and (integerp a) (integerp p))
    (and (equal (loghead 64 (+ a (loghead 64 p))) (loghead 64 (+ a p)))
         (equal (loghead 64 (+ (loghead 64 a) (loghead 64 p))) (loghead 64 (+ a p)))
         (equal (loghead 64 (- (loghead 64 a) (loghead 64 p))) (loghead 64 (- a p)))))
  :hints (("Goal"
           :do-not '(preprocess)
           :use ((:instance bitops::loghead-of-+-of-loghead-same (n 64) (x a) (y (loghead 64 p)))
                 (:instance bitops::loghead-of-+-of-loghead-same (n 64) (x a) (y p))
                 (:instance bitops::loghead-of-+-of-loghead-same (n 64) (x a) (y (- p)))
                 (:instance bitops::loghead-of-+-of-loghead-same (n 64) (x (loghead 64 a)) (y (- p)))
                 (:instance bitops::loghead-of-+-of-loghead-same (n 64) (x (loghead 64 a)) (y (- (loghead 64 p))))
                 s03-negating-a-saved-product-is-the-same-modulo-the-word-width)
           :in-theory (union-theories '(ifix bitops::loghead-of-loghead-2
                                        (:type-prescription acl2::loghead-type) (:e nfix) (:e <) (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-reference-multiply-and-accumulate-select-the-signed-operations
  (implies (member-equal op '(5 6 7))
    (equal (acl2::tp-value (nth op *s14-operation-order*) (list (list nil a) (list nil b) (list nil c)))
           (case op (5 (* a b)) (6 (+ a (* b c))) (otherwise (- a (* b c))))))
  :hints (("Goal" :cases ((equal op 5) (equal op 6) (equal op 7))
           :in-theory (enable acl2::tp-value)))))

(defthm stories260k-fit03-the-wide-product-pipeline-word-denotes-the-reference-of-the-signed-fitting-operands
  (implies (s03-wide-reference-operands-fit-p op a b c)
    (equal (s03-wide-product-result op (loghead 64 a) (loghead 64 b) (loghead 64 c))
           (loghead 64
              (acl2::tp-value (nth op *s14-operation-order*) (list (list nil a) (list nil b) (list nil c))))))
  :hints (("Goal"
           :cases ((equal op 5) (equal op 6) (equal op 7))
           :do-not-induct t
           :use (s03-reference-multiply-and-accumulate-select-the-signed-operations
                 (:instance s03-a-fitting-wide-product-recovers-the-reference-operands-from-the-latched-slices (x a) (y b))
                 (:instance s03-a-fitting-wide-product-recovers-the-reference-operands-from-the-latched-slices (x b) (y c))
                 (:instance s03-the-accumulator-implements-signed-addition-and-subtraction-modulo-the-word-width
                            (p (* b c))))
           :in-theory (e/d (s03-wide-reference-operands-fit-p s03-wide-product-result s03-wide-product-bits
                            s03-wide-product-left s03-wide-product-right s03-wide-product-accumulator
                            s03-the-accumulator-implements-signed-addition-and-subtraction-modulo-the-word-width
                            bitops::loghead-of-+-of-loghead-same
                            bitops::loghead-of-loghead-2)
                           (acl2::tp-value s260-pipeline-values (acl2::tau-system)))))
  :rule-classes nil)
