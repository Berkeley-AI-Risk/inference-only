(in-package "SV")

(include-book "pre-layer-sequence-quiet-prefix" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "shell-before-first-step-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "shell-current-epoch-layer-position" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthm fq565-shell-pre-layer-phase-windows-compose
  (implies (and (natp n) (natp m) (natp k)
                (fq565-shell-pre-layer-phase-window n k outs)
                (fq565-shell-pre-layer-phase-window m (+ k (* 2 n)) outs))
           (fq565-shell-pre-layer-phase-window (+ n m) k outs))
  :hints (("Goal"
           :induct (fq565-shell-pre-layer-phase-window n k outs)
           :in-theory (disable (tau-system) fq565-shell-pre-layer-phase)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :expand ((fq565-shell-pre-layer-phase-window (+ n m) k outs))))
  :rule-classes nil)

(local
 (defthm fq565-shell-drain-state-is-before-layer-or-head-start
   (implies (fq468-shell-empty-prefix-state 23 0 k outs)
            (fq565-shell-pre-layer-phase k outs))
   :hints (("Goal"
            :in-theory (e/d (fq468-shell-empty-prefix-state fq565-shell-pre-layer-phase
                             fq468-shell-prefix-pin fq468-shell-clear-drain-pin fq468-frame-buffer-pin
                             (:e fq468-shell-prefix-admission-ports-fsm-output-map)
                             (:e fq468-shell-clear-drain-ports-fsm-output-map))
                            (lhs-eval-zx lhs-eval-zx-of-cons nth))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq565-g50-clear-drain-history-derives-every-pre-layer-shell-phase
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp stalls) (natp k)
                  (fq468-shell-empty-prefix-state 23 0 k outs)
                  (fq468-shell-clear-drain-history stalls k envs outs))
             (fq565-shell-pre-layer-phase-window (+ 1 stalls) k outs)))
  :hints (("Goal"
           :induct (fq468-shell-clear-drain-history stalls k envs (fq468-outputs envs initst))
           :in-theory (disable (tau-system) fq468-outputs fq468-shell-empty-prefix-state
                               fq468-shell-clear-drain-live-clock fq468-shell-clear-all-services-idle
                               fq565-shell-pre-layer-phase)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/1"
           :use ((:instance fq565-shell-drain-state-is-before-layer-or-head-start
                            (outs (fq468-outputs envs initst))))
           :expand ((fq565-shell-pre-layer-phase-window 1 k (fq468-outputs envs initst)))
           :do-not-induct t)
          ("Subgoal *1/2"
           :use (fq468-g50-qualified-clear-drain-preserves-the-empty-prefix-and-closes-public-transfers
                 (:instance fq565-shell-drain-state-is-before-layer-or-head-start
                            (outs (fq468-outputs envs initst))))
           :expand ((fq565-shell-pre-layer-phase-window (+ 1 stalls) k (fq468-outputs envs initst)))
           :do-not-induct t))
  :rule-classes nil)

(defun fq565-shell-no-step-transfer-prefix (n k outs)
  (if (zp n)
      t
    (and (equal (fq468-shell-prefix-pin 'step-take k outs) 0)
         (fq565-shell-no-step-transfer-prefix (1- n) (+ 2 k) outs))))

(defund fq565-shell-idle-or-failed (k outs)
  (member-equal (fq468-shell-prefix-pin 'phase-seen k outs) '(0 31)))

(local
 (defthm fq565-shell-idle-or-failed-is-before-layer-or-head-start
   (implies (fq565-shell-idle-or-failed k outs)
            (fq565-shell-pre-layer-phase k outs))
   :hints (("Goal"
            :in-theory (enable fq565-shell-idle-or-failed fq565-shell-pre-layer-phase)
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq565-live-tape-and-no-step-retain-the-pre-step-shell
   (let ((outs (fq468-outputs envs initst)))
     (implies (and (fq468-shell-live-tape-clock k envs outs)
                   (fq565-shell-idle-or-failed k outs)
                   (equal (fq468-shell-prefix-pin 'step-take k outs) 0))
              (fq565-shell-idle-or-failed (+ 2 k) outs)))
   :hints (("Goal"
            :use ((:instance fq565-g50-without-a-step-transfer-the-shell-stays-idle-or-failed
                             (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
            :in-theory
            (e/d (fq468-shell-live-tape-clock fq565-shell-idle-or-failed fq468-shell-prefix-pin
                  fq468-shell-tape-count-pin fq468-frame-buffer-pin fq468-clock fq468-outputs
                  (:e fq565-shell-before-step-ports-fsm-output-map)
                  (:e fq468-shell-tape-count-ports-fsm-output-map)
                  (:e fq468-shell-prefix-admission-ports-fsm-output-map)
                  (:e fq565-shell-before-step-ports-fsm-constraints)
                  (:e fq468-shell-tape-count-ports-fsm-constraints))
                 ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                  nth nthcdr take unsigned-byte-p lhprobe-constraintlist-overridemux-eval
                  svex-envlists-ovtestsimilar (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq565-g50-no-earlier-step-transfer-derives-shell-phases-through-the-first-step-clock
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp n) (natp k)
                  (fq565-shell-idle-or-failed k outs)
                  (fq565-shell-no-step-transfer-prefix n k outs)
                  (fq468-shell-live-tape-window (+ 1 n) k envs outs))
             (fq565-shell-pre-layer-phase-window (+ 1 n) k outs)))
  :hints (("Goal"
           :induct (fq565-shell-no-step-transfer-prefix n k (fq468-outputs envs initst))
           :in-theory (disable (tau-system) fq468-outputs fq565-shell-idle-or-failed
                               fq565-shell-pre-layer-phase fq468-shell-live-tape-clock
                               fq468-shell-prefix-pin)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/1"
           :use ((:instance fq565-shell-idle-or-failed-is-before-layer-or-head-start
                            (outs (fq468-outputs envs initst))))
           :expand ((fq565-shell-pre-layer-phase-window 1 k (fq468-outputs envs initst))))
          ("Subgoal *1/2"
           :use (fq565-live-tape-and-no-step-retain-the-pre-step-shell
                 (:instance fq565-shell-idle-or-failed-is-before-layer-or-head-start
                            (outs (fq468-outputs envs initst))))
           :expand ((fq565-shell-pre-layer-phase-window (+ 1 n) k (fq468-outputs envs initst))
                    (fq468-shell-live-tape-window (+ 1 n) k envs (fq468-outputs envs initst)))))
  :rule-classes nil)

(local
 (defthm fq565-shell-replay-and-embedding-phase-excludes-both-starts
   (implies (fq468-shell-replay-position-hold-clock k envs outs)
            (fq565-shell-pre-layer-phase k outs))
   :hints (("Goal"
            :in-theory (enable fq468-shell-replay-position-hold-clock fq565-shell-pre-layer-phase)
            :do-not-induct t))
   :rule-classes nil))

(defthm fq565-g50-qualified-replay-and-embedding-clocks-derive-the-pre-layer-shell-phases
  (implies (fq468-shell-replay-position-hold-window n k envs outs)
           (fq565-shell-pre-layer-phase-window (nfix n) k outs))
  :hints (("Goal"
           :induct (fq468-shell-replay-position-hold-window n k envs outs)
           :in-theory (disable (tau-system) fq468-shell-replay-position-hold-clock
                               fq565-shell-pre-layer-phase)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use fq565-shell-replay-and-embedding-phase-excludes-both-starts))
  :rule-classes nil)
