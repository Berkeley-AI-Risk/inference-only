(in-package "SV")

(include-book "ssv-spec" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-attention-value-alignment-group-input (coordinate vector)
  (loghead 128 (logtail (* 128 (logtail 3 coordinate)) vector)))

(defund fq468-attention-value-aligned-model-lane (vector source target coordinate lane)
  (acl2::ssv-rne-shift
   (logext 16 (logtail (* 16 lane) (fq468-attention-value-alignment-group-input coordinate vector)))
   (- (logext 8 target) (logext 8 source))))
