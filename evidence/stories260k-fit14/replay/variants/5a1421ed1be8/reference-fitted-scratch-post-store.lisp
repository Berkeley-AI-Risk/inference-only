; A canonical prefix extended by one instruction exposes that exact STORE.
(in-package "ACL2")

(include-book "reference-fitted-scratch-transaction" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthmd m5d-original-scratch-value-after-the-next-prefix-store
  (let* ((before (m5d-computational-prefix-at-site pc index ell pos rom tape))
         (tx (tp-transaction (tp-decode (m5d-source-block pc ell pos) index) before rom tape))
         (addr (nth 2 tx))
         (after (m5d-computational-prefix-at-site pc (1+ index) ell pos rom tape)))
    (implies (and (natp index) (not (member-eq (car addr) '(:rom :tape))))
      (equal (tp-read addr after rom tape) (ifix (nth 3 tx)))))
  :hints (("Goal"
    :use ((:instance m5dp-adjacent-pc-within-one-block-is-one-original-transaction (next pc)))
    :in-theory (disable tp-read tp-write tp-transaction tp-decode m5d-source-block
                        m5d-computational-prefix-at-site m5d-prior-clock-blocks)
    :do-not-induct t)))

(defthmd m5d-original-scratch-fit-of-arithmetic-mac-result
  (implies (and (integerp acc) (integerp weight) (integerp value))
    (integerp (s14-m1-op :mac acc weight value)))
  :hints (("Goal" :in-theory (enable s14-m1-op tp-value)))
  :rule-classes :type-prescription)

(defthmd m5d-fitted-scratch-writeback-matches-its-next-prefix-cell
  (let* ((index (m5d-pc-index pc ell pos i j k))
         (tx (m5d-fitted-prefix-transaction pc i j k ell pos rom tape))
         (addr (nth 2 tx)))
    (implies (and (natp index) (not (member-eq (car addr) '(:rom :tape)))
                  (integerp (nth 3 tx)))
      (equal (tp-read addr (m5d-computational-prefix-at-site pc (1+ index) ell pos rom tape)
                     rom tape)
             (nth 3 tx))))
  :hints (("Goal"
    :use ((:instance m5d-original-scratch-value-after-the-next-prefix-store
            (index (m5d-pc-index pc ell pos i j k))))
    :in-theory (union-theories '(m5d-fitted-prefix-transaction ifix) (theory 'minimal-theory))
    :do-not-induct t)))
