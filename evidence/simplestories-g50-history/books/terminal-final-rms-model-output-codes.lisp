(in-package "SV")

(include-book "terminal-final-rms-reference-shape" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-final-rms-result-calendar" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local
 (defthm fq468-capturable-output-values-have-signed-coordinates
   (implies (and (acl2::rp-capturable-mantissas frame) (natp row) (< row (len frame)))
            (and (signed-byte-p 16 (nth row frame))
                 (not (equal (nth row frame) -32768))))
   :hints (("Goal" :induct (nth row frame)
            :in-theory (enable nth acl2::rp-capturable-mantissas acl2::ssv-i16-p
                               signed-byte-p integer-range-p)))
   :rule-classes nil))

(local
 (defthm fq468-signed-output-minimum-has-a-unique-code
   (implies (and (signed-byte-p 16 x) (equal (loghead 16 x) 32768))
            (equal x -32768))
   :hints (("Goal"
            :use ((:instance bitops::cancel-loghead-under-logext (bitops::m 16) (bitops::n 16))
                  (:instance acl2::logext-identity (acl2::size 16) (acl2::i x)))
            :in-theory (disable loghead logext bitops::cancel-loghead-under-logext
                                acl2::logext-identity)
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-capturable-output-values-have-only-legal-encoded-words
   (implies (and (natp n) (natp row) (<= (+ n row) (len frame))
                 (acl2::rp-capturable-mantissas frame))
            (fq468-final-rms-capturable-output-codes n row frame))
   :hints (("Goal" :induct (fq468-final-rms-capturable-output-codes n row frame)
            :in-theory (disable loghead nth acl2::rp-capturable-mantissas))
           ("Subgoal *1/3"
            :use (fq468-capturable-output-values-have-signed-coordinates
                  (:instance fq468-signed-output-minimum-has-a-unique-code (x (nth row frame))))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-final-rms-model-normalized-frame-has-256-legal-output-codes
  (implies (equal (len (cdr frame)) 256)
           (fq468-final-rms-capturable-output-codes
            256 0 (cdr (acl2::fq468-final-rms-reference frame image))))
  :hints (("Goal"
           :use ((:instance fq468-capturable-output-values-have-only-legal-encoded-words
                            (n 256) (row 0) (frame (cdr (acl2::fq468-final-rms-reference frame image)))))
           :in-theory (disable acl2::fq468-final-rms-reference acl2::rp-capturable-mantissas
                               fq468-final-rms-capturable-output-codes)
           :do-not-induct t))
  :rule-classes nil)
