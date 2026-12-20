(in-package "SV")

(include-book "step-reachability-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "step-reachability-decode" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "step-tape-interval" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun fq676-window (n k envs outs)
  (if (zp n)
      t
    (and (fq676-clock-p k envs outs)
         (fq676-window (1- n) (+ 2 k) envs outs))))

; n counts complete clocks strictly before the selected STEP. No phase,
; transfer, serviced command or eventual reply is prescribed.
(defund fq676-from-reset-p (reset n step envs outs)
  (and (natp reset) (natp n)
       (equal step (+ 2 reset (* 2 n)))
       (fq468-shell-committed-prefix-reset-clock reset envs outs)
       (fq676-window n (+ 2 reset) envs outs)))

(local
 (defthm fq676-invariant-at-any-finite-cut
   (let ((outs (fq468-outputs envs initst)))
     (implies (and (natp k) (natp n) (fq676-reached-p k outs)
                   (fq676-window n k envs outs))
              (fq676-reached-p (+ k (* 2 n)) outs)))
   :hints (("Goal"
            :induct (fq676-window n k envs (fq468-outputs envs initst))
            :in-theory (disable (tau-system) fq468-outputs)
            :do-not '(generalize eliminate-destructors))
           ("Subgoal *1/2"
            :use fq676-g50-one-clock-preserves-the-invariant-and-classifies-step
            :do-not-induct t))
   :rule-classes nil))

(defthm fq676-g50-from-reset-idle-has-an-empty-tape-or-an-uncommitted-suffix
  (let* ((outs (fq468-outputs envs initst))
         (tape (fq676-pin 'tape-seen step outs)))
    (implies (fq676-from-reset-p reset n step envs outs)
             (and (fq676-reached-p step outs)
                  (implies (equal (fq676-pin 'phase-seen step outs) 0)
                           (and (equal (fq676-pin 'owner-seen step outs) 0)
                                (or (equal tape 0)
                                    (< (fq676-pin 'committed-seen step outs) tape)))))))
  :hints (("Goal"
           :use ((:instance fq676-g50-board-reset-establishes-the-replay-invariant (k reset))
                 (:instance fq676-invariant-at-any-finite-cut (k (+ 2 reset))))
           :in-theory (e/d (fq676-from-reset-p fq676-reached-p fq676-shell-invariant)
                           ((tau-system) fq468-outputs fq676-window unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)

; Even if a reset interrupts the handshake or a fault wins on this edge,
; a STEP transfer cannot select the saved-frame bypass.
(defthm fq676-g50-no-step-transfer-from-reset-can-enter-direct-rms
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq676-from-reset-p reset n step envs outs)
                  (fq676-clock-p step envs outs)
                  (equal (fq676-pin 'step-take step outs) 1))
             (and (equal (fq676-pin 'need-replay step outs) 1)
                  (< (fq676-pin 'committed-seen step outs) (fq676-pin 'tape-seen step outs))
                  (not (equal (fq676-pin 'phase-seen (+ 2 step) outs) 11)))))
  :hints (("Goal"
           :use (fq676-g50-from-reset-idle-has-an-empty-tape-or-an-uncommitted-suffix
                 (:instance fq676-g50-one-clock-preserves-the-invariant-and-classifies-step
                            (k step)))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(fq676-transfer-result-p fq676-step-effect))
           :do-not-induct t))
  :rule-classes nil)

; Only the transfer's combinational inputs are needed at the selected
; edge. The inductive registers are already known from the prefix.
(defund fq676-step-contact-p (k envs outs)
  (and (fq468-clock (fq676-step-ports-fsm-constraints) k envs outs)
       (equal (fq676-pin 'reset-low-seen k outs) 1)
       (equal (fq676-pin 'reset-rise-seen (+ 1 k) outs) 1)
       (equal (fq676-pin 'reset-after-seen (+ 2 k) outs) 1)
       (equal (fq676-pin 'clear-rise-seen (+ 1 k) outs) 0)
       (unsigned-byte-p 1 (fq676-pin 'clear-low-seen k outs))
       (unsigned-byte-p 1 (fq676-pin 'locked-seen k outs))
       (unsigned-byte-p 1 (fq676-pin 'upstream-seen k outs))
       (unsigned-byte-p 1 (fq676-pin 'child-seen k outs))
       (unsigned-byte-p 1 (fq676-pin 'append-valid-seen k outs))
       (unsigned-byte-p 1 (fq676-pin 'step-valid-seen k outs))
       (unsigned-byte-p 1 (fq676-pin 'matching-seen k outs))
       (unsigned-byte-p 1 (fq676-pin 'hidden-seen k outs))
       (unsigned-byte-p 1 (fq676-pin 'private-fault-seen k outs))))

(defthm fq676-g50-released-step-transfer-enters-replay-or-fails-on-a-private-fault
  (let* ((outs (fq468-outputs envs initst))
         (fault (fq676-pin 'private-fault-seen step outs))
         (tape (fq676-pin 'tape-seen step outs))
         (committed (fq676-pin 'committed-seen step outs))
         (after (+ 2 step)))
    (implies (and (fq676-from-reset-p reset n step envs outs)
                  (fq676-step-contact-p step envs outs)
                  (equal (fq676-pin 'step-take step outs) 1))
             (and (< committed tape)
                  (equal (fq676-pin 'need-replay step outs) 1)
                  (equal (fq676-pin 'position-seen after outs) committed)
                  (equal (fq676-pin 'tape-seen after outs) tape)
                  (equal (fq676-pin 'phase-seen after outs) (if (equal fault 0) 1 31))
                  (equal (fq676-pin 'fail-seen after outs) fault))))
  :hints (("Goal"
           :use (fq676-g50-from-reset-idle-has-an-empty-tape-or-an-uncommitted-suffix
                 (:instance fq676-g50-actual-step-transfer-decode
                            (base-cycle step))
                 (:instance fq676-g50-replay-entry-or-private-protocol-failure
                            (base-cycle step) (base-cycle+1 (+ 1 step)) (base-cycle+2 (+ 2 step))))
           :in-theory (e/d (fq676-reached-p fq676-shell-invariant fq676-step-contact-p
                            fq676-pin fq468-clock fq468-outputs
                            (:e fq676-step-ports-fsm-output-map) (:e fq676-step-spec))
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take unsigned-byte-p
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq676-idle-and-admission-probes-agree
   (and (equal (fq676-pin 'phase-seen k outs)
               (fq468-shell-prefix-pin 'phase-seen k outs))
        (equal (fq676-pin 'committed-seen k outs)
               (fq468-shell-prefix-pin 'committed-seen k outs))
        (equal (fq676-pin 'tape-seen k outs)
               (fq468-shell-prefix-pin 'tape-seen k outs))
        (equal (fq676-pin 'phase-seen k outs)
               (fq661-step-phase-pin 'phase-seen k outs))
        (equal (fq676-pin 'position-seen k outs)
               (fq468-shell-prefix-pin 'next-position k outs)))
   :hints (("Goal"
            :in-theory (e/d (fq676-pin fq468-shell-prefix-pin fq661-step-phase-pin
                             (:e fq676-step-ports-fsm-output-map)
                             (:e fq468-shell-prefix-admission-ports-fsm-output-map)
                             (:e fq661-step-phase-ports-fsm-output-map))
                            (lhs-eval-zx lhs-eval-zx-of-cons nth))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq676-reached-admission-supplies-the-replay-clock
   (implies (and (fq676-reached-p k outs)
                 (fq661-shell-admitted-step-clock-p k envs outs))
            (and (fq468-shell-prefix-replay-step-clock k envs outs)
                 (< (fq468-shell-prefix-pin 'committed-seen k outs)
                    (fq468-shell-prefix-pin 'tape-seen k outs))))
   :hints (("Goal"
            :use fq676-idle-and-admission-probes-agree
            :in-theory (e/d (fq676-reached-p fq676-shell-invariant
                             fq661-shell-admitted-step-clock-p fq468-shell-prefix-replay-step-clock)
                            ((tau-system) unsigned-byte-p fq468-terminal-prefixes-match
                             (:e fq468-terminal-prefixes-match)))
            :do-not-induct t))
   :rule-classes nil))

; Use precisely #661's admission, which permits hidden reuse in isolation.
; The stronger replay clock is a conclusion on a reset-founded history.
(defthm fq676-g50-every-admitted-step-from-reset-enters-replay
  (let* ((outs (fq468-outputs envs initst))
         (committed (fq468-shell-prefix-pin 'committed-seen step outs))
         (tape (fq468-shell-prefix-pin 'tape-seen step outs))
         (after (+ 2 step)))
    (implies (and (fq676-from-reset-p reset n step envs outs)
                  (fq661-shell-admitted-step-clock-p step envs outs))
             (and (equal (fq468-shell-prefix-pin 'step-take step outs) 1)
                  (< committed tape)
                  (fq468-shell-prefix-replay-step-clock step envs outs)
                  (equal (fq676-pin 'phase-seen after outs) 1)
                  (not (equal (fq676-pin 'phase-seen after outs) 11)))))
  :hints (("Goal"
           :use (fq676-g50-from-reset-idle-has-an-empty-tape-or-an-uncommitted-suffix
                 (:instance fq676-reached-admission-supplies-the-replay-clock
                            (k step) (outs (fq468-outputs envs initst)))
                 (:instance fq676-idle-and-admission-probes-agree
                            (k (+ 2 step)) (outs (fq468-outputs envs initst)))
                 fq661-g50-an-admitted-step-enters-the-pipeline-with-the-entry-count)
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
