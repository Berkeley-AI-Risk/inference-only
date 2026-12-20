(in-package "SV")

(include-book "nrm-arith" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "rms-shift-model" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthm fq468-embedding-shift-answer-is-a-signed-sixty-four-bit-word
  (signed-byte-p 64 (mv-nth 1 (acl2::nrm-shift-answer shifted left negative force-zero bad-count)))
  :hints (("Goal" :in-theory (e/d (acl2::nrm-shift-answer)
                                 (acl2::nrm-reverse128 logtail loghead logbitp logxor logext signed-byte-p))))))

(local (defthm fq468-embedding-published-shift-computation-is-signed
  (signed-byte-p 64 (mv-nth 1 (acl2::nrm-shift-compute value shift)))
  :hints (("Goal" :in-theory (e/d (acl2::nrm-shift-compute)
                                 (acl2::nrm-shift-answer acl2::nrm-reverse128 logtail loghead ash signed-byte-p))))))

(local (defthm fq468-embedding-fault-free-scalar-result-is-signed
  (implies (and (signed-byte-p 50 value) (signed-byte-p 9 shift)
                (not (fq468-shift-fault value shift)))
           (signed-byte-p 64 (acl2::ssv-rne-shift value shift)))
  :hints (("Goal"
           :use ((:instance bitops::signed-byte-p-incr (acl2::a 50) (acl2::b 64) (acl2::x value))
                 (:instance acl2::nrm-shift-compute-correct (acl2::value value) (acl2::shift shift))
                 (:instance acl2::nrm-shift-compute-is-the-specification (acl2::value value) (acl2::shift shift))
                 fq468-embedding-published-shift-computation-is-signed)
           :in-theory (e/d (fq468-shift-fault)
                            (bitops::signed-byte-p-incr acl2::nrm-shift-compute-is-the-specification
                             acl2::nrm-shift-compute acl2::nrm-rne-shift-ref acl2::ssv-rne-shift
                             fq468-embedding-published-shift-computation-is-signed signed-byte-p ash))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-embedding-fault-free-signed-shift-word-equals-scalar-rounding
  (implies (and (signed-byte-p 50 value) (signed-byte-p 9 shift)
                (not (fq468-shift-fault value shift)))
           (equal (logext 64 (fq468-shift-word value shift))
                  (acl2::ssv-rne-shift value shift)))
  :hints (("Goal"
           :use (fq468-embedding-fault-free-scalar-result-is-signed
                 (:instance fq468-fault-free-shift-is-the-model-shift-encoding (amount shift))
                 (:instance acl2::logext-identity (size 64) (i (acl2::ssv-rne-shift value shift))))
           :in-theory (e/d (bitops::cancel-loghead-under-logext)
                            (fq468-shift-fault fq468-shift-word acl2::ssv-rne-shift
                             acl2::logext-identity signed-byte-p loghead logext))
           :do-not-induct t))
  :rule-classes nil)
