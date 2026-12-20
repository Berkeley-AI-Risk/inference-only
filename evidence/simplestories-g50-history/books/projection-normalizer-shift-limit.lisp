(in-package "SV")

(include-book "embedding-normalizer-shift-scalar" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

; Even an in-range candidate can ask for a left shift outside the hardware
; limit on a zero row. Use the actual count limit and the SELECT lower bound
; for nonzero rows so the lemma also covers the rotary source exponent range.
(local (fgl::def-fgl-thm fq468-projection-encoded-alignment-within-shift-limit-does-not-fault
  :hyp (and (unsigned-byte-p 50 raw) (unsigned-byte-p 8 exp) (unsigned-byte-p 8 cand)
            (<= (logext 8 exp) 31) (<= -32 (logext 8 cand)) (<= (logext 8 cand) 31)
            (<= -62 (- (logext 8 cand) (logext 8 exp)))
            (<= (acl2::nrm-first-fit (acl2::nrm-fit-length (logext 50 raw)) (logext 8 exp)
                                     (if (equal (logext 50 raw) 0) 1 0))
                (logext 8 cand)))
  :concl (not (fq468-shift-fault (logext 50 raw) (- (logext 8 cand) (logext 8 exp))))))

(defthm fq468-projection-alignment-within-shift-limit-rounds-exactly
  (implies (and (signed-byte-p 50 raw) (signed-byte-p 8 exp) (integerp cand)
                (<= exp 31) (<= -32 cand) (<= cand 31) (<= -62 (- cand exp))
                (<= (acl2::nrm-first-fit (acl2::nrm-fit-length raw) exp (if (equal raw 0) 1 0)) cand))
           (and (not (fq468-shift-fault raw (- cand exp)))
                (equal (logext 64 (fq468-shift-word raw (- cand exp)))
                       (acl2::ssv-rne-shift raw (- cand exp)))))
  :hints (("Goal"
           :use ((:instance fq468-projection-encoded-alignment-within-shift-limit-does-not-fault
                    (raw (loghead 50 raw)) (exp (loghead 8 exp)) (cand (loghead 8 cand)))
                 (:instance fq468-embedding-fault-free-signed-shift-word-equals-scalar-rounding
                    (value raw) (shift (- cand exp))))
           :in-theory (e/d (bitops::cancel-loghead-under-logext acl2::logext-identity
                            signed-byte-p integer-range-p)
                           (acl2::nrm-first-fit acl2::nrm-fit-length fq468-shift-fault
                            fq468-shift-word acl2::ssv-rne-shift loghead logext))
           :do-not-induct t))
  :rule-classes nil)
