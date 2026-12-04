(in-package "SV")
(include-book "native-exp-response-hold-complete" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-exp-rom-captured-known" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))

(defthmd s14-each-exp-latch-is-binary-after-compulsory-physical-reset
  (implies (and (bitp rx) (natp lane) (< lane 8))
    (integerp (s14-exp-latch-word lane (s14-public-native-high (s14-native-cold powerup) 0 rx))))
  :hints (("Goal"
    :use (s14-every-physical-exp-latch-has-a-binary-cold-word
          (:instance s14-exp-physical-reset-preserves-the-latch-word-for-any-prior-state
            (prior (s14-native-cold powerup))))
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-each-exp-latch-stays-binary-under-the-three-physical-response-cases
  (let* ((next (s14-public-native-high prior rst rx))
         (valid (s14-physical-exp-response-valid-word next))
         (endpoint (s14-physical-exp-endpoint-word next)))
    (implies (and (bitp rst) (bitp rx) (natp lane) (< lane 8)
                  (integerp (s14-exp-latch-word lane prior))
                  (bitp valid)
                  (implies (equal valid 1) (bitp endpoint))
                  (implies (and (equal valid 1) (equal endpoint 0))
                    (and (unsigned-byte-p 12 (s14-exp-native-sampled-address prior rst rx))
                         (equal (svex-eval (s14-exp-native-lane-transfer-enabled lane)
                                           (s14-exp-native-rise-expression-env prior rst rx)) 1))))
      (integerp (s14-exp-latch-word lane next))))
  :hints (("Goal"
    :cases ((equal (s14-physical-exp-response-valid-word
                      (s14-public-native-high prior rst rx)) 0)
            (equal (s14-physical-exp-endpoint-word
                      (s14-public-native-high prior rst rx)) 0))
    :use (s14-real-unrequested-exp-clock-keeps-every-prior-latch-word
          s14-real-exp-endpoint-response-keeps-every-prior-latch-word
          s14-an-enabled-physical-exp-latch-captures-a-binary-table-nibble)
    :in-theory (union-theories '(bitp (:e bitp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-integer-lane-projection-implies-a-four-bit-boolean-mask
   (implies (integerp (4vec-concat 4 word 0))
     (4vec-boolmaskp word 15))
   :hints (("Goal" :in-theory (enable 4vec-boolmaskp 4vec-concat 4vec
                              4vec->upper 4vec->lower 2vec-p 2vec->val))
           (bitops::logbitp-reasoning))))

(defthmd s14-binary-exp-latch-justifies-the-real-low-nibble-mask
  (implies (integerp (s14-exp-latch-word lane sequential))
    (4vec-boolmaskp (svex-env-lookup (s14-exp-disabled-lane-register lane "bp_reg_sync")
                                    sequential) 15))
  :hints (("Goal"
    :use ((:instance s14-integer-lane-projection-implies-a-four-bit-boolean-mask
           (word (svex-env-lookup (s14-exp-disabled-lane-register lane "bp_reg_sync") sequential))))
    :in-theory (union-theories '(s14-exp-latch-word) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
