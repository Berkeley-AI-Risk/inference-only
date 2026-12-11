(in-package "ACL2")
(include-book "reference-sampled-timing"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/floor-mod" :dir :system))

(defund s03-reference-sampler-logit-address-p (probe sampled)
  (and (member-eq (tp-get :phase sampled) '(:read-score :gap :lookup :sum))
       (<= (nfix (tp-get :row sampled)) probe)))

(defun-sk s03-reference-sampler-bank-bounds-p (sampled)
  (forall probe
    (implies (unsigned-byte-p 9 probe)
      (let ((word (ts-row probe sampled)))
        (if (s03-reference-sampler-logit-address-p probe sampled)
            (and (signed-byte-p 40 word) (<= word (tp-get :maximum sampled)))
          (and (natp word) (<= word #x40000000))))))
  :rewrite :direct)

(local (defthmd s03-writing-one-reference-field-keeps-the-other-bank-fields
  (equal (tp-get field (tp-set key value sampled))
         (if (equal field key) value (tp-get field sampled)))
  :hints (("Goal"
           :induct (put-assoc-equal key value sampled)
           :in-theory (enable tp-get tp-set put-assoc-equal)))))

(local (defthmd s03-an-incremented-nine-bit-reference-sampler-address-wraps-only-at-the-last-row
  (implies (unsigned-byte-p 9 row)
    (equal (mod (1+ row) 512) (if (equal row 511) 0 (1+ row))))
  :hints (("Goal"
           :use ((:instance mod-of-nonneg-operands-base-case (x (1+ row)) (y 512)))
           :in-theory (e/d (unsigned-byte-p integer-range-p) (mod floor))
           :do-not-induct t))))

(local (defthmd s03-a-nine-bit-sampler-row-does-not-change-under-natural-fix
  (implies (unsigned-byte-p 9 row) (equal (nfix row) row))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p nfix)))))

(local (defthmd s03-integer-fixing-a-natural-mass-does-not-change-it
  (equal (ifix (nfix mass)) (nfix mass))
  :hints (("Goal" :in-theory (enable ifix nfix)))))

(local (defthmd s03-the-sampler-mass-store-is-the-only-reference-clock-that-writes-a-row
  (let ((after (mv-nth 0 (ts-sample-clock rom sampled))) (row (tp-get :row sampled)))
    (implies (s03-reference-sampler-timing-ready-p sampled)
      (and (equal (tp-get :maximum after) (tp-get :maximum sampled))
           (equal (ts-row probe after)
                  (if (and (equal (tp-get :phase sampled) :sum) (equal probe row))
                      (nfix (tp-get :mass sampled))
                    (ts-row probe sampled))))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-sampler-timing-ready-p
                                        ts-sample-clock ts-update ts-write-row ts-row tp-reply
                                        s03-writing-one-reference-field-keeps-the-other-bank-fields
                                        s03-a-nine-bit-sampler-row-does-not-change-under-natural-fix
                                        s03-integer-fixing-a-natural-mass-does-not-change-it
                                        member-equal mv-nth car-cons cdr-cons
                                        (:e equal) (:e endp) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-reference-logit-region-shrinks-by-one-address-on-the-mass-store
  (let ((after (mv-nth 0 (ts-sample-clock rom sampled))) (row (tp-get :row sampled)))
    (implies (and (s03-reference-sampler-timing-ready-p sampled) (unsigned-byte-p 9 probe))
      (equal (s03-reference-sampler-logit-address-p probe after)
             (and (s03-reference-sampler-logit-address-p probe sampled)
                  (not (and (equal (tp-get :phase sampled) :sum) (equal probe row)))))))
  :hints (("Goal"
           :in-theory (e/d (s03-reference-sampler-timing-ready-p s03-reference-sampler-logit-address-p
                            ts-sample-clock ts-update ts-write-row tp-reply
                            s03-writing-one-reference-field-keeps-the-other-bank-fields
                            s03-an-incremented-nine-bit-reference-sampler-address-wraps-only-at-the-last-row
                            unsigned-byte-p integer-range-p)
                           (tp-get tp-set mod floor ts-row ts-cdf-cross-p ts-advance ts-u64 ts-rotl ts-product-step tp-read))
           :do-not-induct t))))

(defthmd s03-the-reference-sampler-retains-bounded-scores-and-masses-as-it-replaces-each-row
  (let ((after (mv-nth 0 (ts-sample-clock rom sampled))))
    (implies (and (s03-reference-sampler-timing-ready-p sampled)
                  (s03-reference-sampler-bank-bounds-p sampled)
                  (implies (equal (tp-get :phase sampled) :sum)
                    (and (natp (tp-get :mass sampled)) (<= (tp-get :mass sampled) #x40000000))))
      (s03-reference-sampler-bank-bounds-p after)))
  :hints (("Goal"
           :expand ((s03-reference-sampler-bank-bounds-p (mv-nth 0 (ts-sample-clock rom sampled))))
           :use ((:instance s03-reference-sampler-bank-bounds-p-necc
                            (probe (s03-reference-sampler-bank-bounds-p-witness (mv-nth 0 (ts-sample-clock rom sampled)))))
                 (:instance s03-the-sampler-mass-store-is-the-only-reference-clock-that-writes-a-row
                            (probe (s03-reference-sampler-bank-bounds-p-witness (mv-nth 0 (ts-sample-clock rom sampled)))))
                 (:instance s03-the-reference-logit-region-shrinks-by-one-address-on-the-mass-store
                            (probe (s03-reference-sampler-bank-bounds-p-witness (mv-nth 0 (ts-sample-clock rom sampled))))))
           :in-theory (union-theories '(nfix natp (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
