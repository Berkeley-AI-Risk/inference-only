(in-package "ACL2")
(include-book "rms-normalize" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "attention-initial" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defthmd s14-positive-sqrt-reference-from-any-positive-integer
 (implies (and (posp rad) (natp acc) (or (posp acc) (posp bit)))
          (posp (tp-root-iter rad bit acc)))
 :hints (("Goal" :induct (tp-root-iter rad bit acc) :in-theory (enable tp-root-iter))
         ("Subgoal *1/3" :cases ((equal bit 1) (equal acc 0))
          :in-theory (enable tp-root-iter posp))))
(defthmd s14-positive-value-has-at-least-one-bit
 (implies (posp x) (posp (integer-length x)))
 :hints (("Goal" :expand (integer-length x) :in-theory (disable integer-length)
          :do-not-induct t)))
(defthmd s14-m1-isqrt-produces-a-positive-integer
 (implies (posp rad) (posp (s14-m1-op :isqrt rad 0 0)))
 :hints (("Goal" :use (s14-positive-value-has-at-least-one-bit
        (:instance s14-positive-sqrt-reference-from-any-positive-integer (bit (integer-length rad)) (acc 0)))
       :in-theory (e/d (s14-m1-op tp-value) (tp-root-iter integer-length)) :do-not-induct t)))
(local (defthm s14-nonnegative-squared-integer
 (implies (integerp x) (<= 0 (* x x))) :hints (("Goal" :cases ((< x 0)) :nonlinearp t))
 :rule-classes nil))
(defthmd s14-rms-squared-sum-always-natural
 (implies (and (integer-listp xs) (natp ss)) (natp (s14-rms-scan xs ss)))
 :hints (("Goal" :induct (s14-rms-scan xs ss)
                 :in-theory (enable integer-listp s14-rms-scan s14-m1-op tp-value))
          ("Subgoal *1/2" :use ((:instance s14-nonnegative-squared-integer (x (car xs)))))))
(defthm s14-source-rms-sequence-is-an-integer-list
 (integer-listp (s14-rms-input-sequence i n ram rom tape))
 :hints (("Goal" :induct (s14-rms-input-sequence i n ram rom tape)
              :in-theory (e/d (s14-rms-input-sequence integer-listp) (tp-read)))))
(defthmd s14-rms-den-read-from-arbitrary-initial-scratch
 (let* ((xs (s14-rms-input-sequence 0 64 ram rom tape)) (ss (s14-rms-scan xs 0))
        (rad (s14-m1-op :mac 10737 ss 256)) (d (s14-m1-op :isqrt rad 0 0))
        (before (tp-run-plan (take 3 (tp-rms gain :x 64 ell pos)) ram rom tape)))
  (and (equal (tp-read '(:den) before rom tape) d) (posp rad) (posp d)))
 :hints (("Goal" :use (s14-real-rms-den-after-the-first-three-blocks
              (:instance s14-rms-squared-sum-always-natural (xs (s14-rms-input-sequence 0 64 ram rom tape)) (ss 0))
              (:instance s14-m1-isqrt-produces-a-positive-integer
               (rad (s14-m1-op :mac 10737 (s14-rms-scan (s14-rms-input-sequence 0 64 ram rom tape) 0) 256))))
   :in-theory (e/d (s14-m1-op tp-value posp)
                 (tp-root-iter integer-length tp-read tp-write tp-run-plan tp-rms s14-rms-input-sequence s14-rms-scan))
   :do-not-induct t)))
(local (defthm s14-rms-setup-keeps-the-x-bank
 (let ((bls (tp-rms gain :x 64 ell pos)))
  (and (s14-body-does-not-write-bank (cadar bls) :x)
       (s14-body-does-not-write-bank (cadr (cadr bls)) :x)
       (s14-body-does-not-write-bank (cadr (caddr bls)) :x)))
 :hints (("Goal" :in-theory (enable tp-rms tp-block s14-body-does-not-write-bank)))))
(defthmd s14-real-first-three-rms-blocks-preserve-every-source-coordinate
 (equal (tp-read (list :x q) (tp-run-plan (take 3 (tp-rms gain :x 64 ell pos)) ram rom tape) rom tape)
        (tp-read (list :x q) ram rom tape))
 :hints (("Goal" :expand ((:free (bls) (take 3 bls)) (:free (bls) (take 2 bls)) (:free (bls) (take 1 bls)))
    :in-theory (e/d (tp-run-plan s14-unwritten-indexed-bank-survives-entire-reference-block)
          (tp-rms tp-run-block tp-count tp-read s14-body-does-not-write-bank s14-reference-span-is-the-m1-block-suffix))
        :do-not-induct t)))
(local (defthmd s14-real-rms-setup-and-gain
 (let* ((bls (tp-rms gain :x 64 ell pos)) (bl (cadddr bls)))
   (equal (tp-run-plan bls ram rom tape)
          (tp-run-block (tp-count bl) bl (tp-run-plan (take 3 bls) ram rom tape) rom tape)))
 :hints (("Goal" :in-theory (e/d (tp-rms tp-block tp-run-plan) (tp-run-block tp-count s14-reference-span-is-the-m1-block-suffix))))))
(defthm s14-real-rms-program-computes-64-a16-coordinates-with-positive-divisor
 (implies (and (natp q) (< q 64) (natp ell))
  (let* ((xs (s14-rms-input-sequence 0 64 ram rom tape))
         (rad (s14-m1-op :mac 10737 (s14-rms-scan xs 0) 256))
         (out (tp-run-plan (tp-rms gain :x 64 ell pos) ram rom tape))
         (den (tp-read '(:den) out rom tape)) (v (tp-read (list :n q) out rom tape))
         (x (tp-read (list :x q) ram rom tape)) (w (s14-rms-gained-word gain ell q ram rom tape)))
    (and (posp den) (equal den (s14-m1-op :isqrt rad 0 0))
         (equal v (s14-rms-gained-coordinate x w den)) (signed-byte-p 16 v)
         (equal (tp-read (list :x q) out rom tape) x)
         (implies (s14-a16-listp xs) (and (unsigned-byte-p 45 rad) (signed-byte-p 48 rad))))))
 :hints (("Goal" :use (s14-real-rms-setup-and-gain s14-rms-den-read-from-arbitrary-initial-scratch
            s14-real-first-three-rms-blocks-preserve-every-source-coordinate
            (:instance s14-m1-rms-64-products-and-radicand-fit (xs (s14-rms-input-sequence 0 64 ram rom tape)))
            (:instance s14-real-rms-gain-block-produces-64-a16-reference-coordinates
                       (ram (tp-run-plan (take 3 (tp-rms gain :x 64 ell pos)) ram rom tape))))
   :in-theory (disable tp-read tp-rms tp-run-plan tp-run-block tp-count s14-rms-scan s14-rms-input-sequence
              s14-m1-op s14-rms-gained-coordinate posp signed-byte-p unsigned-byte-p s14-a16-listp s14-rms-gained-word
              s14-reference-span-is-the-m1-block-suffix)
   :do-not-induct t))
 :rule-classes nil)
