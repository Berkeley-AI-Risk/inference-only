(in-package "ACL2")
(include-book "reference-sampled-bank-bounds"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-sampler-transport"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/floor-mod" :dir :system))

(defund s03-reference-sampler-mass-accumulator-bounded-p (sampled)
  (let ((phase (tp-get :phase sampled)) (total (tp-get :total sampled)))
    (and (natp total)
         (<= total (* #x40000000
                      (if (member-eq phase '(:read-score :gap :lookup :sum))
                          (nfix (tp-get :row sampled))
                        512))))))

(defund s03-reference-sampler-cdf-accumulator-bounded-p (sampled)
  (implies (member-eq (tp-get :phase sampled) '(:read-mass :cross))
    (and (natp (tp-get :prefix sampled))
         (<= (tp-get :prefix sampled) (* #x40000000 (nfix (tp-get :row sampled)))))))

(local (defthmd s03-updating-one-sampler-field-keeps-other-accumulators
  (equal (tp-get key (tp-set field value state))
         (if (eq key field) value (tp-get key state)))
  :hints (("Goal"
           :induct (put-assoc-equal field value state)
           :in-theory (enable eq tp-get tp-set put-assoc-equal)))))

(local (defthmd s03-next-accumulator-row-wraps-only-at-the-last-nine-bit-address
  (implies (unsigned-byte-p 9 row)
    (equal (mod (1+ row) 512) (if (equal row 511) 0 (1+ row))))
  :hints (("Goal"
           :use ((:instance mod-of-nonneg-operands-base-case (x (1+ row)) (y 512)))
           :in-theory (e/d (unsigned-byte-p integer-range-p) (mod floor))
           :do-not-induct t))))

(local (defthmd s03-a-natural-bound-on-the-row-accumulator-extends-by-one-mass
  (implies (and (natp total) (<= total (* #x40000000 row))
                (natp mass) (<= mass #x40000000))
    (and (natp (+ total mass))
         (<= (+ total mass) (* #x40000000 (1+ row)))))
  :hints (("Goal" :do-not-induct t))))

(defthmd s03-sampler-accumulators-remain-bounded-at-each-local-reference-sampler-clock
  (let ((next (mv-nth 0 (ts-sample-clock rom sampled))))
    (implies (and (s03-reference-sampler-timing-ready-p sampled)
                  (s03-reference-sampler-mass-accumulator-bounded-p sampled)
                  (s03-reference-sampler-cdf-accumulator-bounded-p sampled)
                  (implies (equal (tp-get :phase sampled) :sum)
                    (and (natp (tp-get :mass sampled)) (<= (tp-get :mass sampled) #x40000000)))
                  (implies (equal (tp-get :phase sampled) :cross)
                    (and (natp (tp-get :row-data sampled)) (<= (tp-get :row-data sampled) #x40000000))))
      (and (s03-reference-sampler-mass-accumulator-bounded-p next)
           (s03-reference-sampler-cdf-accumulator-bounded-p next))))
  :hints (("Goal"
           :use ((:instance s03-a-natural-bound-on-the-row-accumulator-extends-by-one-mass
                            (row (tp-get :row sampled)) (mass (tp-get :mass sampled)) (total (tp-get :total sampled)))
                 (:instance s03-a-natural-bound-on-the-row-accumulator-extends-by-one-mass
                            (row (tp-get :row sampled)) (mass (tp-get :row-data sampled)) (total (tp-get :prefix sampled))))
           :in-theory (e/d (s03-reference-sampler-timing-ready-p s03-reference-sampler-mass-accumulator-bounded-p
                            s03-reference-sampler-cdf-accumulator-bounded-p
                            ts-sample-clock ts-update ts-write-row tp-reply
                            s03-updating-one-sampler-field-keeps-other-accumulators
                            s03-next-accumulator-row-wraps-only-at-the-last-nine-bit-address
                            unsigned-byte-p integer-range-p)
                           (tp-get tp-set mod floor ts-row ts-cdf-cross-p ts-advance ts-u64 ts-rotl ts-product-step tp-read))
           :do-not-induct t)))

(defthmd s03-the-related-reference-accumulator-bounds-imply-the-exact-physical-widths
  (let ((phase (tp-get :phase sampled)) (total (tp-get :total sampled)))
    (implies (and (s03-reference-sampler-timing-ready-p sampled)
                  (s03-reference-sampler-mass-accumulator-bounded-p sampled)
                  (s03-reference-sampler-cdf-accumulator-bounded-p sampled))
      (and (unsigned-byte-p 40 total)
           (implies (equal phase :sum) (unsigned-byte-p 39 total))
           (implies (equal phase :cross) (unsigned-byte-p 39 (tp-get :prefix sampled))))))
  :hints (("Goal"
           :in-theory (enable s03-reference-sampler-timing-ready-p s03-reference-sampler-mass-accumulator-bounded-p
                              s03-reference-sampler-cdf-accumulator-bounded-p unsigned-byte-p integer-range-p)
           :do-not-induct t)))
