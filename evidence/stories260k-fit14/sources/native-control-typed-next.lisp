(in-package "SV")
(include-book "native-known-controls-sample" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-public-known-kind" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-core-known-cells" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-front-owner-step" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s14-next-core-control-masks*
  (s14-public-width-masks
    '(("i" ("core" . "weight_ii") 9) ("j" ("core" . "weight_jj") 8)
      ("k" ("core" . "kk") 3) ("pc" ("core" . "pc") 8) ("age" ("core" . "age") 7)
      ("fault" ("core" . "fault") 1) ("winner" "winner" 9))))

(defund s14-core-control-words-known (registers)
  (svex-env-check-boolmasks *s14-next-core-control-masks* registers))

(local
 (defthmd s14-native-next-public-masks-follow-from-the-physical-registers
   (implies (and (bitp rst) (bitp rx)
                 (s14-native-legal-control-statep prior)
                 (s14-core-control-words-known (s14-public-native-high prior rst rx)))
     (s14-native-previous-controls-known (s14-public-native-high prior rst rx)))
   :hints (("Goal"
      :use (s14-native-legal-control-state-supplies-every-fitted-public-mask
            s14-native-next-busy-bit-is-known
            s14-native-next-sending-bit-is-known
            s14-native-next-length-bits-are-known
            s14-native-next-raw-cache-bits-are-known
            s14-native-next-parser-index-bits-are-known
            s14-native-next-parser-opcode-bits-are-known
            s14-native-next-parser-low-bits-are-known
            s14-native-next-parser-high-bits-are-known
            s14-native-next-parser-crc-bits-are-known
            s14-native-next-rx-valid-bit-is-known
            s14-native-next-rx-byte-bits-are-known
            s14-native-next-tx-index-bits-are-known
            s14-native-response-kind-used-bits-stay-known
            s14-native-next-response-low-bits-are-known
            s14-native-next-response-high-bit-is-known
            s14-native-next-response-crc-bits-are-known
            s14-native-next-tx-counter-bits-are-known
            s14-native-next-tx-bit-index-bits-are-known
            s14-native-next-tx-shift-bits-are-known
            s14-native-next-uart-busy-bit-is-known
            s14-native-next-layer-bits-are-known
            s14-native-next-position-bits-are-known
            s14-native-next-last-position-bits-are-known)
      :in-theory (union-theories '(s14-native-previous-controls-known s14-core-control-words-known
             svex-env-check-boolmasks (:e svar-p) (:e s14-public-register-key)
             (:e endp) (:e car) (:e cdr) car-cons cdr-cons)
             (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-native-legal-control-state-preserved-with-known-core-successor
  (implies (and (bitp rst) (bitp rx) (s14-native-legal-control-statep prior)
                (s14-core-control-words-known (s14-public-native-high prior rst rx)))
     (s14-native-legal-control-statep (s14-public-native-high prior rst rx)))
  :hints (("Goal"
    :use (s14-native-next-public-masks-follow-from-the-physical-registers
          s14-native-serial-and-owner-control-step
          s14-typed-native-control-registers-supply-every-owner-input-mask)
    :in-theory (union-theories '(s14-native-legal-control-statep) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
