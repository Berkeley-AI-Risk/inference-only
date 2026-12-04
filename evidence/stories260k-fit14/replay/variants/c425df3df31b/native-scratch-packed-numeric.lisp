(in-package "SV")
(include-book "centaur/sv/svex/rsh-concat" :dir :system)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthmd s14-scratch-two-valued-concat-is-logapp
   (implies (and (natp n) (integerp low) (integerp high))
     (equal (4vec-concat n low high) (logapp n low high)))
   :hints (("Goal" :in-theory (e/d (4vec-concat 4vec-p 2vec-p 2vec->val
                      4vec->upper 4vec->lower 4vec 2vec natp)
                     (logapp))))))

(local
 (defthmd s14-scratch-two-valued-right-shift-is-logtail
   (implies (and (natp n) (integerp word))
     (equal (4vec-rsh n word) (logtail n word)))
   :hints (("Goal" :in-theory (e/d (4vec-rsh 4vec-shift-core 4vec-p 2vec-p
                       2vec->val 4vec->upper 4vec->lower 4vec 2vec natp logtail)
                     (ash))))))

(defthmd s14-scratch-bounded-concat-preserves-the-combined-width
  (implies (and (natp n) (equal (4vec-concat 1 high 0) high))
    (equal (4vec-concat (1+ n) (4vec-concat n low high) 0)
           (4vec-concat n low high)))
  :hints (("Goal"
    :use ((:instance 4vec-concat-associative (w1 (1+ n)) (w2 n)
            (a low) (b high) (c 0)))
    :in-theory (e/d (2vec-p 2vec->val 2vec natp 4vec->upper 4vec->lower)
                   (4vec-concat-associative 4vec-concat))
    :do-not-induct t)))

(defthmd s14-scratch-binary-packing-has-a-known-prefix-and-high-bit
  (let ((word (4vec-concat n low high)))
    (implies (and (natp n) (4vec-p high) (natp word)
                  (equal (4vec-concat n low 0) low)
                  (equal (4vec-concat 1 high 0) high))
      (and (natp low) (equal (loghead n low) low) (bitp high)
           (equal word (logapp n low high)))))
  :hints (("Goal"
    :use ((:instance 4vec-concat-associative (w1 n) (w2 n)
             (a low) (b high) (c 0))
          (:instance 4vec-rsh-of-concat (sh n) (w n) (x low) (y high))
          (:instance s14-scratch-two-valued-concat-is-logapp
             (low (4vec-concat n low high)) (high 0))
          (:instance s14-scratch-two-valued-right-shift-is-logtail
             (word (4vec-concat n low high)))
          (:instance bitops::unsigned-byte-p-of-loghead
             (bitops::size1 1) (bitops::size 1) (bitops::i high)))
    :in-theory (e/d (2vec-p 2vec->val 2vec natp 4vec->upper 4vec->lower
                     s14-scratch-two-valued-concat-is-logapp
                     bitops::logapp-of-j-0 bitp unsigned-byte-p integer-range-p)
                   (4vec-concat-associative 4vec-rsh-of-concat 4vec-concat 4vec-rsh
                    logapp loghead logtail))
    :do-not-induct t)))
