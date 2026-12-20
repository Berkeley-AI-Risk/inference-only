(in-package "SV")

(include-book "pre-layer-sequence-origin-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "shell-prefix-step-replay" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq565-shell-pre-layer-phase (k outs)
  (let ((phase (fq468-shell-prefix-pin 'phase-seen k outs)))
    (and (unsigned-byte-p 5 phase)
         (not (member-equal phase '(5 16))))))

(defun fq565-shell-pre-layer-phase-window (n k outs)
  (if (zp n)
      t
    (and (fq565-shell-pre-layer-phase k outs)
         (fq565-shell-pre-layer-phase-window (1- n) (+ 2 k) outs))))

(defund fq565-sequencer-has-no-layer-owner (k outs)
  (member-equal (fq468-layer-sequence-ingress-pin 'phase-seen k outs) '(0 7)))

(defund fq565-pre-layer-sequence-control-bits-defined (k outs)
  (and (unsigned-byte-p 1 (fq468-layer-sequence-ingress-pin 'protocol-seen k outs))
       (unsigned-byte-p 1 (fq468-layer-sequence-ingress-pin 'fault-seen k outs))))

(defun fq565-pre-layer-defined-clock-window (n k envs outs)
  (if (zp n)
      t
    (and (fq565-initial-rms-live-clock k envs outs)
         (fq565-pre-layer-sequence-control-bits-defined k outs)
         (fq565-pre-layer-defined-clock-window (1- n) (+ 2 k) envs outs))))

(local
 (defthm fq565-pre-layer-probes-share-the-sequencer-and-datapath-wires
   (let ((shell (fq565-shell-before-layer-start-ports-fsm-output-map))
         (gate (fq565-datapath-offer-gate-ports-fsm-output-map)))
     (and (equal (fq468-frame-buffer-pin shell 'shell-phase-seen k outs)
                 (fq468-shell-prefix-pin 'phase-seen k outs))
          (equal (fq468-frame-buffer-pin shell 'sequence-start k outs)
                 (fq468-layer-sequence-ingress-pin 'start-seen k outs))
          (equal (fq468-frame-buffer-pin shell 'head-offer k outs)
                 (fq565-initial-rms-pin 'head-seen k outs))
          (equal (fq468-frame-buffer-pin gate 'sequence-phase-seen k outs)
                 (fq468-layer-sequence-ingress-pin 'phase-seen k outs))
          (equal (fq468-frame-buffer-pin gate 'stage-offer k outs)
                 (fq565-initial-rms-pin 'issue-seen k outs))
          (equal (fq468-layer-sequence-ingress-pin 'next-phase k outs)
                 (fq468-layer-sequence-ingress-pin 'phase-seen k outs))
          (equal (fq565-initial-rms-pin 'reset-low-seen k outs)
                 (fq468-layer-sequence-ingress-pin 'reset-low-seen k outs))
          (equal (fq565-initial-rms-pin 'reset-rise-seen k outs)
                 (fq468-layer-sequence-ingress-pin 'reset-rise-seen k outs))
          (equal (fq565-initial-rms-pin 'reset-after-seen k outs)
                 (fq468-layer-sequence-ingress-pin 'reset-after-seen k outs))
          (equal (fq565-initial-rms-pin 'clear-low-seen k outs)
                 (fq468-layer-sequence-ingress-pin 'clear-low-seen k outs))
          (equal (fq565-initial-rms-pin 'clear-rise-seen k outs)
                 (fq468-layer-sequence-ingress-pin 'clear-rise-seen k outs))))
   :hints (("Goal"
            :in-theory
            (e/d (fq468-shell-prefix-pin fq468-layer-sequence-ingress-pin fq565-initial-rms-pin
                  fq468-frame-buffer-pin (:e fq565-shell-before-layer-start-ports-fsm-output-map)
                  (:e fq565-datapath-offer-gate-ports-fsm-output-map)
                  (:e fq468-shell-prefix-admission-ports-fsm-output-map)
                  (:e fq468-layer-sequence-ingress-ports-fsm-output-map)
                  (:e fq565-initial-rms-ports-fsm-output-map))
                 (lhs-eval-zx lhs-eval-zx-of-cons nth))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq565-g50-sampled-layer-clear-establishes-the-unowned-sequence-phase
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq565-initial-rms-clear-clock k envs outs)
                  (fq565-pre-layer-sequence-control-bits-defined k outs))
             (fq565-sequencer-has-no-layer-owner (+ 2 k) outs)))
  :hints (("Goal"
           :use ((:instance fq565-g50-sampled-clear-leaves-the-sequencer-idle-or-failed
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq565-pre-layer-probes-share-the-sequencer-and-datapath-wires
                            (outs (fq468-outputs envs initst)))
                 (:instance fq565-pre-layer-probes-share-the-sequencer-and-datapath-wires
                            (k (+ 1 k)) (outs (fq468-outputs envs initst)))
                 (:instance fq565-pre-layer-probes-share-the-sequencer-and-datapath-wires
                            (k (+ 2 k)) (outs (fq468-outputs envs initst))))
           :in-theory
           (e/d (fq565-initial-rms-clear-clock fq565-initial-rms-healthy-clock
                 fq565-pre-layer-sequence-control-bits-defined fq565-sequencer-has-no-layer-owner
                 fq468-layer-sequence-ingress-pin fq468-frame-buffer-pin fq468-clock fq468-outputs
                 (:e fq468-layer-sequence-ingress-ports-fsm-output-map)
                 (:e fq468-layer-sequence-ingress-ports-fsm-constraints)
                 (:e fq565-initial-rms-ports-fsm-constraints))
                ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                 nth nthcdr take unsigned-byte-p lhprobe-constraintlist-overridemux-eval
                 svex-envlists-ovtestsimilar (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq565-native-health-supplies-an-unforced-offer-sample
   (implies (svex-envlists-ovtestsimilar (take 3 samples) '(nil nil nil))
            (svex-envlists-ovtestsimilar (take 1 samples) '(nil)))
   :hints (("Goal" :in-theory (enable take svex-envlists-ovtestsimilar)))
   :rule-classes nil))

(defthm fq565-g50-no-shell-start-and-unowned-sequence-close-the-datapath-offers
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq565-initial-rms-live-clock k envs outs)
                  (fq565-pre-layer-sequence-control-bits-defined k outs)
                  (fq565-shell-pre-layer-phase k outs)
                  (fq565-sequencer-has-no-layer-owner k outs))
             (and (fq565-initial-rms-quiet-clock k envs outs)
                  (fq565-sequencer-has-no-layer-owner (+ 2 k) outs))))
  :hints (("Goal"
           :use ((:instance fq565-native-health-supplies-an-unforced-offer-sample
                            (samples (nthcdr k envs)))
                 (:instance fq565-g50-shell-outside-layer-and-head-start-closes-both-starts (base-cycle k))
                 (:instance fq565-g50-idle-or-failed-sequencer-cannot-offer-a-datapath-stage (base-cycle k))
                 (:instance fq565-g50-without-a-layer-start-the-sequencer-remains-idle-or-failed
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq565-pre-layer-probes-share-the-sequencer-and-datapath-wires
                            (outs (fq468-outputs envs initst)))
                 (:instance fq565-pre-layer-probes-share-the-sequencer-and-datapath-wires
                            (k (+ 1 k)) (outs (fq468-outputs envs initst)))
                 (:instance fq565-pre-layer-probes-share-the-sequencer-and-datapath-wires
                            (k (+ 2 k)) (outs (fq468-outputs envs initst))))
           :in-theory
           (e/d (fq565-initial-rms-quiet-clock fq565-initial-rms-live-clock fq565-initial-rms-healthy-clock
                 fq565-shell-pre-layer-phase fq565-sequencer-has-no-layer-owner
                 fq565-pre-layer-sequence-control-bits-defined fq468-layer-sequence-ingress-pin
                 fq468-frame-buffer-pin fq468-clock fq468-outputs
                 (:e fq565-shell-before-layer-start-ports-fsm-output-map)
                 (:e fq565-datapath-offer-gate-ports-fsm-output-map)
                 (:e fq468-layer-sequence-ingress-ports-fsm-output-map)
                 (:e fq565-shell-before-layer-start-ports-fsm-constraints)
                 (:e fq565-datapath-offer-gate-ports-fsm-constraints)
                 (:e fq468-layer-sequence-ingress-ports-fsm-constraints)
                 (:e fq565-initial-rms-ports-fsm-constraints)
                 lhprobe-constraintlist-overridemux-eval)
                ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                 nth nthcdr take unsigned-byte-p svex-envlists-ovtestsimilar
                 (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq565-g50-pre-layer-clock-history-derives-the-empty-datapath-offer-window
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp n) (natp k)
                  (fq565-sequencer-has-no-layer-owner k outs)
                  (fq565-shell-pre-layer-phase-window n k outs)
                  (fq565-pre-layer-defined-clock-window n k envs outs))
             (and (fq565-initial-rms-quiet-prefix n k envs outs)
                  (fq565-sequencer-has-no-layer-owner (+ k (* 2 n)) outs))))
  :hints (("Goal"
           :induct (fq565-pre-layer-defined-clock-window n k envs (fq468-outputs envs initst))
           :in-theory (disable (tau-system) fq468-outputs fq565-sequencer-has-no-layer-owner
                               fq565-initial-rms-live-clock fq565-shell-pre-layer-phase
                               fq565-pre-layer-sequence-control-bits-defined fq565-initial-rms-quiet-clock)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use fq565-g50-no-shell-start-and-unowned-sequence-close-the-datapath-offers))
  :rule-classes nil)
