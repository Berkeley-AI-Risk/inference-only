(in-package "SV")

(include-book "initial-rms-owner-prefix" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "layer-sequence-ingress-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "layer-successor-sequence-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-layer-zero-exponent-wire-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund fq565-initial-rms-interface-clock (k envs outs)
  (and (fq565-initial-rms-live-clock k envs outs)
       (fq468-hidden-rms-sequencer-live-clock k envs outs)
       (fq468-clock (fq468-layer-zero-exponent-wire-edge-fsm-constraints) k envs outs)
       (equal (fq565-initial-rms-pin 'head-seen k outs) 0)))

(local
 (defthm fq565-initial-rms-ports-share-the-stage-and-exponent-wires
  (let ((exp-map (fq468-layer-zero-exponent-wire-edge-fsm-output-map)))
    (and (equal (fq565-initial-rms-pin 'issue-seen k outs)
                (fq468-successor-sequence-pin 'issue-valid k outs))
         (equal (fq565-initial-rms-pin 'stage-seen k outs)
                (fq468-successor-sequence-pin 'issue-stage k outs))
         (equal (fq565-initial-rms-pin 'layer-seen k outs)
                (fq468-successor-sequence-pin 'issue-layer k outs))
         (equal (fq565-initial-rms-pin 'position-seen k outs)
                (fq468-successor-sequence-pin 'issue-position k outs))
         (equal (fq565-initial-rms-pin 'ready k outs)
                (fq468-successor-sequence-pin 'ready-seen k outs))
         (equal (fq565-initial-rms-pin 'exponent-seen k outs)
                (fq468-frame-buffer-pin exp-map 'datapath-input k outs))
         (equal (fq468-layer-sequence-ingress-pin 'saved-exp-seen k outs)
                (fq468-frame-buffer-pin exp-map 'sequence-seen k outs))
         (equal (fq468-layer-sequence-ingress-pin 'phase-seen k outs)
                (fq468-successor-sequence-pin 'phase-seen k outs))
         (equal (fq468-layer-sequence-ingress-pin 'stage-seen k outs)
                (fq468-successor-sequence-pin 'stage-seen k outs))
         (equal (fq468-layer-sequence-ingress-pin 'layer-seen k outs)
                (fq468-successor-sequence-pin 'layer-seen k outs))
         (equal (fq468-layer-sequence-ingress-pin 'position-seen k outs)
                (fq468-successor-sequence-pin 'position-seen k outs))
         (equal (fq468-successor-sequence-pin 'next-phase k outs)
                (fq468-successor-sequence-pin 'phase-seen k outs))
         (equal (fq468-successor-sequence-pin 'next-stage k outs)
                (fq468-successor-sequence-pin 'stage-seen k outs))
         (equal (fq468-successor-sequence-pin 'next-layer k outs)
                (fq468-successor-sequence-pin 'layer-seen k outs))
         (equal (fq468-successor-sequence-pin 'next-position k outs)
                (fq468-successor-sequence-pin 'position-seen k outs))))
  :hints (("Goal"
           :in-theory
           (e/d (fq565-initial-rms-pin fq468-successor-sequence-pin fq468-layer-sequence-ingress-pin
                 fq468-frame-buffer-pin (:e fq565-initial-rms-ports-fsm-output-map)
                 (:e fq468-successor-sequence-ports-fsm-output-map)
                 (:e fq468-layer-sequence-ingress-ports-fsm-output-map)
                 (:e fq468-layer-zero-exponent-wire-edge-fsm-output-map))
                (lhs-eval-zx lhs-eval-zx-of-cons nth))
           :do-not-induct t))
  :rule-classes nil))

(local
 (defthm fq565-initial-rms-issue-has-an-unforced-low-phase
   (implies (svex-envlists-ovtestsimilar (take 3 samples) '(nil nil nil))
            (svex-envlists-ovtestsimilar (take 1 samples) '(nil)))
   :hints (("Goal" :in-theory (enable take svex-envlists-ovtestsimilar)))
   :rule-classes nil))

(defthm fq565-g50-finishing-embedding-ingress-offers-the-owned-rms-position-and-exponent
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (unsigned-byte-p 11 position) (unsigned-byte-p 8 code)
                  (fq468-layer-sequence-ingress-state 2 0 position code k outs)
                  (fq565-initial-rms-interface-clock k envs outs))
             (and (equal (fq565-initial-rms-pin 'issue-seen k outs) 1)
                  (equal (fq565-initial-rms-pin 'stage-seen k outs) 0)
                  (equal (fq565-initial-rms-pin 'layer-seen k outs) 0)
                  (equal (fq565-initial-rms-pin 'position-seen k outs) position)
                  (equal (fq565-initial-rms-pin 'exponent-seen k outs) code))))
  :hints (("Goal"
           :use ((:instance fq565-initial-rms-ports-share-the-stage-and-exponent-wires
                            (outs (fq468-outputs envs initst)))
                 (:instance fq565-initial-rms-issue-has-an-unforced-low-phase
                            (samples (nthcdr k envs)))
                 (:instance fq468-g50-successor-sequencer-offers-the-owned-stage-before-ready
                            (base-cycle k))
                 (:instance fq468-g50-sequencer-exponent-wire-reaches-the-datapath
                            (base-cycle k)))
           :in-theory
           (e/d (fq565-initial-rms-interface-clock fq468-hidden-rms-sequencer-live-clock
                 fq468-layer-sequence-ingress-state fq468-successor-sequence-pin fq468-frame-buffer-pin
                 fq468-clock fq468-outputs (:e fq468-successor-sequence-ports-fsm-output-map)
                 (:e fq468-layer-zero-exponent-wire-edge-fsm-output-map))
                ((tau-system) fq565-initial-rms-live-clock fsm-eval g50-candidate-board-fsm
                 lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take unsigned-byte-p
                 lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                 (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq565-g50-first-ingress-rms-transfer-gives-both-rtl-owners-the-replay-position
  (let ((outs (fq468-outputs envs initst))
        (next (+ 2 k)))
    (implies (and (unsigned-byte-p 11 position) (unsigned-byte-p 8 code)
                  (fq468-layer-sequence-ingress-state 2 0 position code k outs)
                  (fq565-initial-rms-empty-owner k outs)
                  (fq565-initial-rms-interface-clock k envs outs))
             (and (equal (fq565-initial-rms-pin 'accepted k outs) 1)
                  (fq565-first-rms-datapath-owner position code next outs)
                  (fq468-hidden-rms-sequencer-owns-stage 3 0 0 position next outs))))
  :hints (("Goal"
           :use (fq565-g50-finishing-embedding-ingress-offers-the-owned-rms-position-and-exponent
                 fq565-g50-first-rms-offer-claims-the-empty-datapath-at-the-replay-position
                 (:instance fq565-initial-rms-ports-share-the-stage-and-exponent-wires
                            (outs (fq468-outputs envs initst)))
                 (:instance fq565-initial-rms-ports-share-the-stage-and-exponent-wires
                            (k (+ 2 k)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-successor-sequencer-holds-the-issued-stage-until-ready
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory
           (e/d (fq565-initial-rms-interface-clock fq468-hidden-rms-sequencer-live-clock
                 fq468-layer-sequence-ingress-state fq468-hidden-rms-sequencer-owns-stage
                 fq468-successor-sequence-pin fq468-frame-buffer-pin fq468-clock fq468-outputs
                 (:e fq468-successor-sequence-ports-fsm-output-map))
                ((tau-system) fq565-initial-rms-live-clock fsm-eval g50-candidate-board-fsm
                 lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take unsigned-byte-p
                 lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                 (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)
