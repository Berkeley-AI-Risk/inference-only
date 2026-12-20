(in-package "SV")

(include-book "layer-successor-sequence-state" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund fq468-hidden-rms-sequencer-live-clock (k envs outs)
  (and (fq468-clock (fq468-successor-sequence-ports-fsm-constraints) k envs outs)
       (equal (fq468-successor-sequence-pin 'rst-seen k outs) 1)
       (equal (fq468-successor-sequence-pin 'rr-seen (+ 1 k) outs) 1)
       (equal (fq468-successor-sequence-pin 'ra-seen (+ 2 k) outs) 1)
       (equal (fq468-successor-sequence-pin 'clear-seen k outs) 0)
       (equal (fq468-successor-sequence-pin 'clr-r-seen (+ 1 k) outs) 0)
       (equal (fq468-successor-sequence-pin 'fault-seen k outs) 0)
       (equal (fq468-successor-sequence-pin 'sticky-seen k outs) 0)))
