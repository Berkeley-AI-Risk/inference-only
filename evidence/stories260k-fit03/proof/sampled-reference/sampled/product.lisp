(in-package "ACL2")
(include-book "sampler" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "kestrel/arithmetic-light/floor" :dir :system))
(local (include-book "kestrel/arithmetic-light/mod" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "ihs/logops-lemmas" :dir :system))

(defun ts-product-clock-loop (clocks word total work)
  (if (zp clocks) (nfix work)
    (ts-product-clock-loop
     (1- clocks) (floor (nfix word) 2) (nfix total)
     (ts-product-step work total (mod (nfix word) 2)))))

(defun ts-consumed-bits (clocks word)
  (if (zp clocks) 0
    (+ (mod (nfix word) 2)
       (* 2 (ts-consumed-bits (1- clocks) (floor (nfix word) 2))))))

(local (defthm ts-consumed-bits-natural
  (natp (ts-consumed-bits clocks word))
  :rule-classes :type-prescription))

(local (defthm ts-floor-half-with-integer-addend
  (implies (and (integerp carry) (integerp prefix))
           (equal (floor (+ carry (* 2 prefix)) 2) (+ prefix (floor carry 2))))
  :hints (("Goal"
           :use ((:instance floor-of-times-1/2 (a (+ carry (* 2 prefix))))
                 (:instance floor-of-times-1/2 (a carry)))
           :in-theory (disable floor-of-times-1/2)))))

(local (defthm ts-floor-of-product-stage
  (implies (and (integerp carry) (integerp prefix) (natp clocks))
           (equal (floor (+ (floor carry 2) prefix) (expt 2 clocks))
                  (floor (+ carry (* 2 prefix)) (expt 2 (+ 1 clocks)))))
  :hints (("Goal"
           :use ((:instance floor-of-floor
                            (i (+ carry (* 2 prefix))) (j1 2) (j2 (expt 2 clocks))))
           :in-theory (disable floor-of-floor)))))

(defthm ts-product-loop-sums-the-consumed-bits
  (implies (and (natp clocks) (natp word) (natp total) (natp work))
           (equal (ts-product-clock-loop clocks word total work)
                  (floor (+ work (* total (ts-consumed-bits clocks word)))
                         (expt 2 clocks))))
  :hints (("Goal" :induct (ts-product-clock-loop clocks word total work)
           :in-theory (disable floor mod))))

(defthm ts-consumed-bits-when-all-bits-fit
  (implies (unsigned-byte-p clocks word)
           (equal (ts-consumed-bits clocks word) word))
  :hints (("Goal" :induct (ts-consumed-bits clocks word)
           :in-theory (enable unsigned-byte-p integer-range-p))))

(local (defthm ts-u64-of-an-unsigned-64-bit-word
  (implies (unsigned-byte-p 64 word)
           (equal (ts-u64 word) word))
  :hints (("Goal" :use ((:instance logand-with-mask
                                  (mask #xffffffffffffffff) (size 64) (i word)))
           :in-theory (enable ts-u64)))))

(defthm ts-64-product-clocks-compute-the-sampling-target
  (implies (and (unsigned-byte-p 64 word) (natp total))
           (equal (ts-product-clock-loop 64 word total 0) (ts-target word total)))
  :hints (("Goal" :use ((:instance ts-product-loop-sums-the-consumed-bits
                                  (clocks 64) (work 0))
                        (:instance ts-consumed-bits-when-all-bits-fit (clocks 64)))
           :in-theory (e/d (ts-target floor-normalize-denominator)
                           (floor-of-*-of-/-and-1 ts-u64
                            ts-product-clock-loop ts-consumed-bits
                            ts-consumed-bits-when-all-bits-fit
                            ts-product-loop-sums-the-consumed-bits)))))
