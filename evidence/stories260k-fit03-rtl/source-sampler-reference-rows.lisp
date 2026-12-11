(in-package "SV")
(include-book "sampler-physical-mass-store"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampled-reference/sampled/service"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defun-sk s03-packed-sampler-rows-match-reference-p (packed sampled)
  (forall probe
    (implies (unsigned-byte-p 9 probe)
      (equal (s03-read-physical-sampler-row probe packed)
             (loghead 40 (acl2::ts-row probe sampled)))))
  :rewrite :direct)

(local (defthmd s03-reading-a-sampled-reference-field-after-a-field-update
  (equal (acl2::tp-get field (acl2::tp-set key value state))
         (if (equal field key) value (acl2::tp-get field state)))
  :hints (("Goal" :induct (put-assoc-equal key value state)
           :in-theory (enable acl2::tp-set acl2::tp-get put-assoc-equal)))))

(defthmd s03-a-logical-sampler-row-write-changes-only-the-addressed-word
  (equal (acl2::ts-row probe (acl2::ts-write-row index value sampled))
         (if (equal probe index) (ifix value) (acl2::ts-row probe sampled)))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::ts-row acl2::ts-write-row
                                        s03-reading-a-sampled-reference-field-after-a-field-update
                                        (:e equal))
                                      (theory 'minimal-theory)))))

(local (defthmd s03-a-31-bit-mass-is-already-a-40-bit-integer-word
  (implies (unsigned-byte-p 31 mass)
    (and (equal (ifix mass) mass) (equal (loghead 40 mass) mass)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p ifix acl2::loghead-identity)))))

(defthm stories260k-fit03-writing-one-exact-mass-preserves-agreement-of-all-512-physical-and-reference-rows
  (let ((packed-next (s03-physical-mass-store index mass packed))
        (reference-next (acl2::ts-write-row index mass sampled)))
    (implies (and (unsigned-byte-p 9 index) (unsigned-byte-p 31 mass)
                  (s03-packed-sampler-rows-match-reference-p packed sampled))
      (s03-packed-sampler-rows-match-reference-p packed-next reference-next)))
  :hints (("Goal"
           :use ((:instance s03-packed-sampler-rows-match-reference-p-necc
                            (probe (s03-packed-sampler-rows-match-reference-p-witness
                                    (s03-physical-mass-store index mass packed)
                                    (acl2::ts-write-row index mass sampled))))
                 (:instance stories260k-fit03-source-mass-store-replaces-the-score-and-holds-all-other-rows
                            (probe (s03-packed-sampler-rows-match-reference-p-witness
                                    (s03-physical-mass-store index mass packed)
                                    (acl2::ts-write-row index mass sampled))))
                 s03-a-31-bit-mass-is-already-a-40-bit-integer-word)
           :expand ((s03-packed-sampler-rows-match-reference-p
                     (s03-physical-mass-store index mass packed) (acl2::ts-write-row index mass sampled)))
           :in-theory (union-theories '(s03-a-logical-sampler-row-write-changes-only-the-addressed-word)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
