(in-package "SV")

(include-book "shell-layer-ingress-wires" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "layer-sequence-ingress-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-shell-layer-ingress-pin (name k outs)
  (fq468-frame-buffer-pin (fq468-shell-layer-ingress-wires-fsm-output-map) name k outs))

(defund fq468-shell-layer-ingress-clock (k envs outs)
  (and (natp k) (< k (len envs))
       (lhprobe-constraintlist-overridemux-eval
        (fq468-shell-layer-ingress-wires-fsm-constraints) (nthcdr k envs) (nthcdr k outs))
       (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))))

(defthm fq468-g50-shell-start-admits-the-replay-position-and-embedding-exponent
  (let* ((outs (fq468-outputs envs initst))
         (position (fq468-shell-layer-ingress-pin 'position-seen k outs))
         (code (fq468-shell-layer-ingress-pin 'exponent-seen k outs)))
    (implies (and (fq468-shell-layer-ingress-clock k envs outs)
                  (fq468-layer-sequence-ingress-clock k envs outs)
                  (equal (fq468-shell-layer-ingress-pin 'offer-seen k outs) 1)
                  (equal (fq468-shell-layer-ingress-pin 'busy-seen k outs) 0)
                  (equal (fq468-shell-layer-ingress-pin 'head-seen k outs) 0)
                  (equal (fq468-layer-sequence-ingress-pin 'phase-seen k outs) 0)
                  (equal (fq468-layer-sequence-ingress-pin 'fault-seen k outs) 0)
                  (equal (fq468-layer-sequence-ingress-pin 'locked-seen k outs) 1)
                  (equal (fq468-layer-sequence-ingress-pin 'upstream-seen k outs) 0)
                  (equal (fq468-layer-sequence-ingress-pin 'matching-seen k outs) 1)
                  (unsigned-byte-p 11 position)
                  (unsigned-byte-p 8 code) (signed-byte-p 6 (logext 8 code)))
             (fq468-layer-sequence-start-clock position code k envs outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-shell-start-offer-and-descriptor-drive-the-semantic-ingress (base-cycle k)))
           :in-theory (e/d (fq468-shell-layer-ingress-clock fq468-shell-layer-ingress-pin
                            fq468-layer-sequence-start-clock fq468-layer-sequence-ingress-pin
                            fq468-frame-buffer-pin fq468-outputs)
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take fq468-layer-sequence-ingress-clock signed-byte-p logext
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-shell-row-offer-qualifies-the-native-ingress-sample
  (let* ((outs (fq468-outputs envs initst))
         (valid (fq468-shell-layer-ingress-pin 'valid-seen k outs))
         (cursor (fq468-shell-layer-ingress-pin 'row-seen k outs))
         (word (fq468-shell-layer-ingress-pin 'word-seen k outs)))
    (implies (and (fq468-shell-layer-ingress-clock k envs outs)
                  (fq468-layer-sequence-ingress-clock k envs outs)
                  (unsigned-byte-p 1 valid) (unsigned-byte-p 8 cursor) (unsigned-byte-p 16 word)
                  (implies (equal valid 1) (and (equal cursor row) (not (equal word 32768)))))
             (fq468-layer-sequence-row-sample valid row k envs outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-shell-row-and-marker-drive-the-actual-sequencer-input (base-cycle k))
                 fq468-g50-shell-row-valid-and-sequencer-ingress-valid-share-the-physical-signal)
           :in-theory (e/d (fq468-shell-layer-ingress-clock fq468-shell-layer-ingress-pin
                            fq468-layer-sequence-row-sample fq468-layer-sequence-ingress-pin
                            fq468-frame-buffer-pin fq468-outputs)
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take fq468-layer-sequence-ingress-clock
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)
