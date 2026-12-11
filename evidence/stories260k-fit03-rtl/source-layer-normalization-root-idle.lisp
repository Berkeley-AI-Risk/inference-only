(in-package "SV")
(include-book "source-pre-head-idle-engine"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "root-math/root-math" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthmd s03-the-consumed-reference-root-result-is-a-typed-idle-source-engine
  (implies (unsigned-byte-p 45 rad)
    (s03-typed-idle-engine-p :root (s14-root-slot-state 128 rad cold)))
  :hints (("Goal"
           :use ((:instance s14-root-invariant-at-every-digit (i 23)))
           :in-theory (e/d (s03-typed-idle-engine-p s14-root-slot-state s14-root-answer
                            s14-root-cold s14-root-idle-inputsp s14-root-wordsp s14-root-invariant
                            s14-root-shift bitops::unsigned-byte-p-of-loghead
                            unsigned-byte-p integer-range-p)
                           (s14-root-digits s14-root-prefix s14-root-correct-p loghead ash))
           :do-not-induct t)))
