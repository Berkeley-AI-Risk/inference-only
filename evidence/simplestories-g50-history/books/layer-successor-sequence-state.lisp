(in-package "SV")

(include-book "layer-successor-sequence-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-frame-buffer-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund fq468-successor-sequence-pin (key k outs)
  (fq468-frame-buffer-pin (fq468-successor-sequence-ports-fsm-output-map) key k outs))

(defund fq468-hidden-rms-sequencer-owns-stage (phase stage layer position k outs)
  (and (equal (fq468-successor-sequence-pin 'phase-seen k outs) phase)
       (equal (fq468-successor-sequence-pin 'stage-seen k outs) stage)
       (equal (fq468-successor-sequence-pin 'layer-seen k outs) layer)
       (equal (fq468-successor-sequence-pin 'position-seen k outs) position)))
