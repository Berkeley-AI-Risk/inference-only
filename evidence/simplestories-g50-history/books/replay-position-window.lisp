(in-package "SV")

(include-book "replay-position-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "step-tape-interval" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-layer-five-stream-contacts" :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; Use the retirement probes even at admission. A STEP reusing a saved
; hidden frame can enter RMS directly and is not a replaying STEP.
(defthm fq672-g50-replay-admission-puts-the-position-inside-the-tape
  (let* ((outs (fq468-outputs envs initst))
         (start (+ 2 step))
         (pos (fq468-terminal-layer-five-shell-pin 'position-seen start outs))
         (tape (fq468-terminal-layer-five-shell-pin 'tape-seen start outs)))
    (implies (fq468-shell-prefix-replay-step-clock step envs outs)
             (and (equal pos (fq468-shell-prefix-pin 'committed-seen step outs))
                  (equal tape (fq468-shell-prefix-pin 'tape-seen step outs))
                  (< pos tape))))
  :hints (("Goal"
           :use ((:instance fq468-g50-idle-shell-admits-append-or-step-using-its-actual-prefix
                            (base-cycle step) (base-cycle+1 (+ 1 step)) (base-cycle+2 (+ 2 step))))
           :in-theory (e/d (fq468-shell-prefix-replay-step-clock fq468-shell-prefix-pin
                            fq468-terminal-layer-five-shell-pin fq468-frame-buffer-pin
                            fq468-clock fq468-outputs
                            (:e fq468-shell-prefix-admission-ports-fsm-output-map)
                            (:e fq468-terminal-layer-five-shell-ports-fsm-output-map)
                            (:e fq468-shell-prefix-admission-spec))
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take unsigned-byte-p fq468-terminal-prefixes-match
                            (:e fq468-terminal-prefixes-match)
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq672-position-and-phase-use-the-same-clock
   (equal (fq661-step-phase-ports-fsm-constraints)
          (fq468-terminal-layer-five-shell-ports-fsm-constraints))
   :hints (("Goal"
            :in-theory (union-theories (theory 'minimal-theory)
                        '((:e fq661-step-phase-ports-fsm-constraints)
                          (:e fq468-terminal-layer-five-shell-ports-fsm-constraints)))))
   :rule-classes nil))

; The #661 phase clock supplies the busy and next-prefix-match wires
; as well as the counter and position bits.
(local
 (defthm fq672-sampled-replay-position-stays-below-the-old-count
   (let* ((outs (fq468-outputs envs initst))
          (phase (fq468-shell-tape-count-pin 'phase-seen k outs))
          (pos (fq468-terminal-layer-five-shell-pin 'position-seen k outs))
          (tape (fq468-terminal-layer-five-shell-pin 'tape-seen k outs)))
     (implies (and (fq661-step-phase-clock-p k envs outs)
                   (fq661-step-released-p k outs) (fq661-step-clear-low-p k outs)
                   (<= 1 phase) (<= phase 20) (< pos tape))
              (< (fq468-terminal-layer-five-shell-pin 'position-seen (+ 2 k) outs) tape)))
   :hints (("Goal"
            :use (fq672-position-and-phase-use-the-same-clock
                  (:instance fq672-g50-busy-replay-position-update
                             (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
            :in-theory (e/d (fq661-step-phase-clock-p fq661-step-phase-pin fq661-step-binary-contacts-p
                             fq661-step-released-p fq661-step-clear-low-p fq468-clock fq468-outputs
                             fq468-shell-tape-count-pin fq468-terminal-layer-five-shell-pin
                             fq468-frame-buffer-pin
                             (:e fq661-step-phase-ports-fsm-output-map)
                             (:e fq468-shell-tape-count-ports-fsm-output-map)
                             (:e fq468-terminal-layer-five-shell-ports-fsm-output-map)
                             (:e fq468-terminal-layer-five-shell-spec))
                            ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                             nth nthcdr take unsigned-byte-p
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                             (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq672-same-physical-tape-register
   (equal (fq468-terminal-layer-five-shell-pin 'tape-seen k outs)
          (fq468-shell-tape-count-pin 'count-seen k outs))
   :hints (("Goal"
            :in-theory (e/d (fq468-terminal-layer-five-shell-pin fq468-frame-buffer-pin
                             fq468-shell-tape-count-pin
                             (:e fq468-terminal-layer-five-shell-ports-fsm-output-map)
                             (:e fq468-shell-tape-count-ports-fsm-output-map))
                            (lhs-eval-zx lhs-eval-zx-of-cons nth))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq672-g50-a-retained-edge-preserves-the-strict-replay-bound
  (let* ((outs (fq468-outputs envs initst))
         (phase (fq468-shell-tape-count-pin 'phase-seen k outs))
         (after (+ 2 k)))
    (implies (and (not (fq661-step-exit-reason k outs))
                  (fq661-step-phase-clock-p k envs outs)
                  (fq468-shell-live-tape-clock k envs outs)
                  (<= 1 phase) (<= phase 20)
                  (< (fq468-terminal-layer-five-shell-pin 'position-seen k outs)
                     (fq468-terminal-layer-five-shell-pin 'tape-seen k outs)))
             (< (fq468-terminal-layer-five-shell-pin 'position-seen after outs)
                (fq468-terminal-layer-five-shell-pin 'tape-seen after outs))))
  :hints (("Goal"
           :use (fq672-sampled-replay-position-stays-below-the-old-count
                 fq565-g50-the-live-shell-pipeline-holds-its-tape-count
                 (:instance fq672-same-physical-tape-register (outs (fq468-outputs envs initst)))
                 (:instance fq672-same-physical-tape-register
                            (k (+ 2 k)) (outs (fq468-outputs envs initst))))
           :in-theory (enable fq661-step-exit-reason)
           :do-not-induct t))
  :rule-classes nil)

; Induct down exactly the retained prefix. An exit before the horizon
; and a zero-length prefix both leave the starting comparison intact.
(local
 (defthm fq672-carry-the-bound-to-the-cut
   (let* ((outs (fq468-outputs envs initst))
          (n (fq661-step-interval-length horizon k outs))
          (end (+ k (* 2 n))))
     (implies (and (natp k) (fq661-step-prefix-qualified-p horizon k envs outs)
                   (fq565-shell-live-pipeline-window n k envs outs)
                   (< (fq468-terminal-layer-five-shell-pin 'position-seen k outs)
                      (fq468-terminal-layer-five-shell-pin 'tape-seen k outs)))
              (< (fq468-terminal-layer-five-shell-pin 'position-seen end outs)
                 (fq468-terminal-layer-five-shell-pin 'tape-seen end outs))))
   :hints (("Goal"
            :induct (fq661-step-interval-length horizon k (fq468-outputs envs initst))
            :in-theory (disable (tau-system) fq468-outputs)
            :do-not '(generalize eliminate-destructors))
           ("Subgoal *1/1"
            :use fq672-g50-a-retained-edge-preserves-the-strict-replay-bound
            :do-not-induct t)
           ("Subgoal *1/2"
            :use fq672-g50-a-retained-edge-preserves-the-strict-replay-bound
            :do-not-induct t)
           ("Subgoal *1/3"
            :use fq672-g50-a-retained-edge-preserves-the-strict-replay-bound
            :do-not-induct t))
   :rule-classes nil))

(defthm fq672-g50-replay-position-is-inside-the-tape-at-the-cut
  (let* ((outs (fq468-outputs envs initst))
         (start (+ 2 step))
         (end (fq661-step-interval-end horizon start outs)))
    (implies (and (natp step) (natp horizon)
                  (< (+ start (* 2 horizon)) (len envs))
                  (fq468-shell-prefix-replay-step-clock step envs outs)
                  (fq661-step-prefix-qualified-p horizon start envs outs))
             (< (fq468-terminal-layer-five-shell-pin 'position-seen end outs)
                (fq468-terminal-layer-five-shell-pin 'tape-seen end outs))))
  :hints (("Goal"
           :use (fq672-g50-replay-admission-puts-the-position-inside-the-tape
                 fq661-g50-admitted-step-derives-the-tape-window-to-its-first-exit
                 (:instance fq672-carry-the-bound-to-the-cut (k (+ 2 step))))
           :in-theory (e/d (fq661-step-interval-end)
                           ((tau-system) fq468-outputs fq661-step-interval-length
                            fq565-shell-live-pipeline-window fq661-step-prefix-qualified-p
                            fq661-step-no-tape-write-p))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq672-g50-replay-position-is-inside-the-tape-at-every-retained-sample
  (let* ((outs (fq468-outputs envs initst))
         (start (+ 2 step))
         (sample (+ start (* 2 offset))))
    (implies (and (natp step) (natp horizon) (natp offset)
                  (< (+ start (* 2 horizon)) (len envs))
                  (fq468-shell-prefix-replay-step-clock step envs outs)
                  (fq661-step-prefix-qualified-p horizon start envs outs)
                  (<= offset (fq661-step-interval-length horizon start outs)))
             (< (fq468-terminal-layer-five-shell-pin 'position-seen sample outs)
                (fq468-terminal-layer-five-shell-pin 'tape-seen sample outs))))
  :hints (("Goal"
           :use ((:instance fq661-any-index-in-the-step-interval-has-a-qualified-shorter-cut
                            (k (+ 2 step)) (outs (fq468-outputs envs initst)))
                 (:instance fq661-step-cut-is-bounded
                            (k (+ 2 step)) (outs (fq468-outputs envs initst)))
                 (:instance fq672-g50-replay-position-is-inside-the-tape-at-the-cut
                            (horizon offset)))
           :in-theory (e/d (fq661-step-interval-end)
                           ((tau-system) fq468-outputs fq661-step-interval-length
                            fq661-step-prefix-qualified-p))
           :do-not-induct t))
  :rule-classes nil)
