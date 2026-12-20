(in-package "SV")

(include-book "embedding-normalizer-shift-scalar" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

; Even when a row does not fit i16, the preceding SELECT pass bounds any
; left shift. With source <= 17, zero rows and an upper-clamped candidate
; cannot request a shift below the hardware's negative-count limit.
(local (fgl::def-fgl-thm fq468-projection-encoded-first-fit-alignment-does-not-fault
  :hyp (and (unsigned-byte-p 50 raw) (unsigned-byte-p 8 exp) (unsigned-byte-p 8 cand)
            (<= (logext 8 exp) 17)
            (<= -32 (logext 8 cand)) (<= (logext 8 cand) 31)
            (<= (acl2::nrm-first-fit (acl2::nrm-fit-length (logext 50 raw)) (logext 8 exp)
                                     (if (equal (logext 50 raw) 0) 1 0))
                (logext 8 cand)))
  :concl (not (fq468-shift-fault (logext 50 raw) (- (logext 8 cand) (logext 8 exp))))))

(defthm fq468-projection-at-or-above-first-fit-shifts-without-a-fault
  (implies (and (signed-byte-p 50 raw) (signed-byte-p 8 exp) (integerp cand)
                (<= exp 17) (<= -32 cand) (<= cand 31)
                (<= (acl2::nrm-first-fit (acl2::nrm-fit-length raw) exp (if (equal raw 0) 1 0)) cand))
           (not (fq468-shift-fault raw (- cand exp))))
  :hints (("Goal"
           :use ((:instance fq468-projection-encoded-first-fit-alignment-does-not-fault
                    (raw (loghead 50 raw)) (exp (loghead 8 exp)) (cand (loghead 8 cand))))
           :in-theory (e/d (bitops::cancel-loghead-under-logext acl2::logext-identity
                            signed-byte-p integer-range-p)
                           (acl2::nrm-first-fit acl2::nrm-fit-length fq468-shift-fault
                            loghead logext))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-projection-at-or-above-first-fit-returns-exact-scalar-rounding
  (implies (and (signed-byte-p 50 raw) (signed-byte-p 8 exp) (integerp cand)
                (<= exp 17) (<= -32 cand) (<= cand 31)
                (<= (acl2::nrm-first-fit (acl2::nrm-fit-length raw) exp (if (equal raw 0) 1 0)) cand))
           (and (not (fq468-shift-fault raw (- cand exp)))
                (equal (logext 64 (fq468-shift-word raw (- cand exp)))
                       (acl2::ssv-rne-shift raw (- cand exp)))))
  :hints (("Goal"
           :use (fq468-projection-at-or-above-first-fit-shifts-without-a-fault
                 (:instance fq468-embedding-fault-free-signed-shift-word-equals-scalar-rounding
                   (value raw) (shift (- cand exp))))
           :in-theory (e/d (signed-byte-p integer-range-p)
                           (acl2::nrm-first-fit acl2::nrm-fit-length fq468-shift-fault
                            fq468-shift-word acl2::ssv-rne-shift logext))
           :do-not-induct t))
  :rule-classes nil)
