(in-package "ACL2")
(include-book "reference-sampled-head-logit-schedule"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))
(local (include-book "centaur/bitops/floor-mod" :dir :system))

(local (defthmd s03-the-logit-column-is-an-integer-from-zero-through-sixty-three
  (implies (natp index) (unsigned-byte-p 6 (mod index 64)))
  :hints (("Goal"
           :use ((:instance mod-type (x index) (y 64))
                 (:instance mod-bounded-by-modulus (x index) (y 64)))
           :in-theory (e/d (mod unsigned-byte-p integer-range-p) (floor mod-type mod-bounded-by-modulus))
           :do-not-induct t))))

(local (defthmd s03-the-logit-column-is-the-remainder-after-removing-complete-rows
  (implies (natp index)
    (equal (- index (* 64 (floor index 64))) (mod index 64)))
  :hints (("Goal" :in-theory (e/d (mod) (floor)) :do-not-induct t))))

(defthmd s03-the-next-head-instruction-is-in-the-same-row-unless-the-current-column-is-last
  (implies (natp index)
    (equal (floor (1+ index) 64)
           (if (equal (mod index 64) 63) (1+ (floor index 64))
             (floor index 64))))
  :hints (("Goal"
           :use (s03-the-logit-column-is-an-integer-from-zero-through-sixty-three
                 s03-the-logit-column-is-the-remainder-after-removing-complete-rows
                 (:instance floor-unique (num (1+ index)) (div 64) (quot (floor index 64)))
                 (:instance floor-unique (num (1+ index)) (div 64) (quot (1+ (floor index 64)))))
           :in-theory (e/d (unsigned-byte-p integer-range-p) (floor mod))
           :do-not-induct t)))

(defthmd s03-a-valid-head-instruction-index-identifies-a-nine-bit-logit-row
  (implies (unsigned-byte-p 15 index)
    (unsigned-byte-p 9 (floor index 64)))
  :hints (("Goal"
           :use ((:instance floor-bounded-by-/ (x index) (y 64)))
           :in-theory (e/d (unsigned-byte-p integer-range-p) (floor floor-bounded-by-/))
           :do-not-induct t)))
