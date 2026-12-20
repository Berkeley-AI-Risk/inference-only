(in-package "SV")

(include-book "replay-position-window" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "replay-rms-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "step-tape-retirement" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

; A commit that chooses RMS only gives tape <= position+1. The strict
; bound carried from admission rules out the otherwise possible overshoot.
(local
 (defthm fq672-discrete-replay-alternatives
   (implies (and (integerp position) (integerp tape) (< position tape)
                 (equal phase (if (< (+ 1 position) tape) 1 11)))
            (and (or (equal phase 1) (equal phase 11))
                 (iff (equal phase 11) (equal tape (+ 1 position)))
                 (iff (equal phase 1) (< (+ 1 position) tape))))
   :rule-classes nil))

(local
 (defthm fq672-writeback-samples-integer-counters
   (implies (fq468-terminal-shell-commit-writeback-clock k envs outs)
            (and (integerp (fq468-terminal-layer-five-shell-pin 'position-seen k outs))
                 (integerp (fq468-terminal-layer-five-shell-pin 'tape-seen k outs))))
   :hints (("Goal" :in-theory (enable fq468-terminal-shell-commit-writeback-clock
                                      unsigned-byte-p integer-range-p)))
   :rule-classes nil))

; No calendar is needed for this physical statement. Even the match of
; the six prefixes is derived if the next state is observed to be RMS.
(defthm fq672-g50-rms-entry-at-a-replay-commit-implies-the-exact-tape-count
  (let* ((outs (fq468-outputs envs initst))
         (start (+ 2 step))
         (check (+ start (* 2 offset)))
         (position (fq468-terminal-layer-five-shell-pin 'position-seen check outs)))
    (implies (and (natp step) (natp horizon) (natp offset)
                  (< (+ start (* 2 horizon)) (len envs))
                  (fq468-shell-prefix-replay-step-clock step envs outs)
                  (fq661-step-prefix-qualified-p horizon start envs outs)
                  (<= offset (fq661-step-interval-length horizon start outs))
                  (fq468-terminal-shell-commit-writeback-clock check envs outs)
                  (equal (fq468-terminal-layer-five-shell-pin 'phase-seen (+ 2 check) outs) 11))
             (and (equal (fq468-terminal-layer-five-shell-pin 'tape-seen check outs)
                         (+ 1 position))
                  (fq468-terminal-prefixes-match
                   6 (fq468-terminal-prefix-pin 'prefixes-seen check outs) (+ 1 position)))))
  :hints (("Goal"
           :use (fq672-g50-replay-position-is-inside-the-tape-at-every-retained-sample
                 (:instance fq468-g50-shell-uses-the-six-committed-prefixes-to-replay-or-start-final-rms
                            (k (+ (+ 2 step) (* 2 offset))))
                 (:instance fq672-writeback-samples-integer-counters
                            (k (+ (+ 2 step) (* 2 offset))) (outs (fq468-outputs envs initst))))
           :in-theory (e/d () ((tau-system) fq468-outputs fq661-step-interval-length
                                fq661-step-prefix-qualified-p fq468-terminal-prefixes-match
                                (:e fq468-terminal-prefixes-match)))
           :do-not-induct t))
  :rule-classes nil)

; Here neither branch is assumed. The position argument is the actual
; authenticated six-layer position at this check, on these same outputs.
(defthm fq672-g50-authenticated-replay-enters-final-rms-iff-the-tape-is-exhausted
  (let* ((outs (fq468-outputs envs initst))
         (start (+ 2 step))
         (check (+ (fq468-kv-authenticated-commit-end calendar k) (* 2 wait)))
         (tape (fq468-terminal-layer-five-shell-pin 'tape-seen check outs))
         (phase (fq468-terminal-layer-five-shell-pin 'phase-seen (+ 2 check) outs)))
    (implies (and (natp step) (natp horizon)
                  (< (+ start (* 2 horizon)) (len envs))
                  (fq468-shell-prefix-replay-step-clock step envs outs)
                  (fq661-step-prefix-qualified-p horizon start envs outs)
                  (equal check (fq661-step-interval-end horizon start outs))
                  (fq468-kv-authenticated-terminal-shell-window calendar position k wait envs outs))
             (and (or (equal phase 1) (equal phase 11))
                  (iff (equal phase 11) (equal tape (+ 1 position)))
                  (iff (equal phase 1) (< (+ 1 position) tape)))))
  :hints (("Goal"
           :use (fq672-g50-replay-position-is-inside-the-tape-at-the-cut
                 fq468-g50-six-modeled-cache-commits-supply-the-actual-shell-prefix-check
                 (:instance fq672-writeback-samples-integer-counters
                            (k (+ (fq468-kv-authenticated-commit-end calendar k) (* 2 wait)))
                            (outs (fq468-outputs envs initst)))
                 (:instance fq672-discrete-replay-alternatives
                   (tape (fq468-terminal-layer-five-shell-pin 'tape-seen
                           (+ (fq468-kv-authenticated-commit-end calendar k) (* 2 wait))
                           (fq468-outputs envs initst)))
                   (phase (fq468-terminal-layer-five-shell-pin 'phase-seen
                            (+ 2 (+ (fq468-kv-authenticated-commit-end calendar k) (* 2 wait)))
                            (fq468-outputs envs initst)))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(fq468-kv-authenticated-terminal-shell-window))
           :do-not-induct t))
  :rule-classes nil)

; The live, idle RMS receiver gives an observable tail criterion. The
; transfer is a conclusion in both cases, with no scheduled RMS phase.
(defthm fq672-g50-final-rms-start-transfer-iff-tape-count-is-position-plus-one
  (let* ((outs (fq468-outputs envs initst))
         (start (+ 2 step))
         (check (+ (fq468-kv-authenticated-commit-end calendar k) (* 2 wait)))
         (after (+ 2 check))
         (ports (fq468-final-rms-input-edge-fsm-output-map))
         (tape (fq468-terminal-layer-five-shell-pin 'tape-seen check outs)))
    (implies (and (natp step) (natp horizon)
                  (< (+ start (* 2 horizon)) (len envs))
                  (fq468-shell-prefix-replay-step-clock step envs outs)
                  (fq661-step-prefix-qualified-p horizon start envs outs)
                  (equal check (fq661-step-interval-end horizon start outs))
                  (fq468-kv-authenticated-terminal-shell-window calendar position k wait envs outs)
                  (fq468-g50-final-rms-input-live after envs outs)
                  (equal (fq468-projection-tile-pin 'phase-seen ports after outs) 0)
                  (equal (fq468-projection-tile-pin 'elapsed-seen ports after outs) 0))
             (iff (equal (fq468-projection-tile-pin 'start-transfer ports after outs) 1)
                  (equal tape (+ 1 position)))))
  :hints (("Goal"
           :use (fq672-g50-authenticated-replay-enters-final-rms-iff-the-tape-is-exhausted
                 (:instance fq672-g50-live-idle-rms-distinguishes-the-two-retirement-branches
                    (k (+ 2 (+ (fq468-kv-authenticated-commit-end calendar k) (* 2 wait))))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq672-epoch-retirement-sample-is-the-observed-interval-end
   (equal (fq565-epoch-step-tape-sample events quiet epoch
            (fq661-step-interval-length horizon
               (+ 2 (fq565-epoch-step-admission-clock events quiet epoch)) outs))
          (fq661-step-interval-end horizon
             (+ 2 (fq565-epoch-step-admission-clock events quiet epoch)) outs))
   :hints (("Goal" :in-theory (enable fq565-epoch-step-tape-sample fq661-step-interval-end)))))

(local
 (defthm fq672-post-reset-sample-is-natural
   (implies (natp reset) (natp (+ 2 reset)))
   :rule-classes nil))

; Discharge the specific #661 calendar obligation at the physical
; transfer. Neither tape equality nor publication length is an input.
(defthm fq672-g50-the-replay-tail-supplies-the-publication-length-and-final-rms
  (let* ((outs (fq468-outputs envs initst))
         (epoch (+ 2 reset))
         (step (fq565-epoch-step-admission-clock events quiet epoch))
         (start (+ 2 step))
         (check (+ (fq468-kv-authenticated-commit-end calendar k) (* 2 wait))))
    (implies (and (natp reset) (natp step) (natp horizon)
                  (< (+ start (* 2 horizon)) (len envs))
                  (fq468-shell-committed-prefix-reset-clock reset envs outs)
                  (fq468-epoch-publication-calendar events quiet epoch envs outs)
                  (fq468-shell-prefix-replay-step-clock step envs outs)
                  (fq661-step-prefix-qualified-p horizon start envs outs)
                  (equal check (fq661-step-interval-end horizon start outs))
                  (fq468-kv-authenticated-terminal-shell-window calendar position k wait envs outs)
                  (natp frame-end) (natp commit-wait)
                  (equal check (+ frame-end (* 2 commit-wait)))
                  (fq468-terminal-layer-five-capture-hold-window (+ 2 commit-wait) frame-end envs outs)
                  (fq468-terminal-tail-rms-input-controls check envs outs)
                  (equal (fq468-projection-tile-pin 'start-transfer
                           (fq468-final-rms-input-edge-fsm-output-map) (+ 2 check) outs) 1))
             (and (equal (fq468-terminal-layer-five-shell-pin 'tape-seen check outs)
                         (+ 1 position))
                  (equal (len events) (+ 1 position))
                  (fq468-kv-calendar-publishes-modeled-words calendar 0 position envs outs)
                  (fq468-terminal-captured-frame-start-clocks frame-end commit-wait envs outs))))
  :hints (("Goal"
           :use ((:instance fq672-g50-final-rms-start-transfer-iff-tape-count-is-position-plus-one
                            (step (fq565-epoch-step-admission-clock events quiet (+ 2 reset))))
                 (:instance fq661-g50-admitted-step-derives-the-tape-window-to-its-first-exit
                            (step (fq565-epoch-step-admission-clock events quiet (+ 2 reset))))
                 (:instance fq661-interval-length-is-natural
                            (k (+ 2 (fq565-epoch-step-admission-clock events quiet (+ 2 reset))))
                            (outs (fq468-outputs envs initst)))
                 fq672-post-reset-sample-is-natural
                 fq468-g50-sampled-reset-initializes-the-shared-reference-epoch
                 (:instance fq565-g50-epoch-publications-determine-the-live-step-tape-count
                            (epoch (+ 2 reset))
                            (clocks (fq661-step-interval-length horizon
                                      (+ 2 (fq565-epoch-step-admission-clock events quiet (+ 2 reset)))
                                      (fq468-outputs envs initst))))
                 fq661-g50-the-derived-step-interval-qualifies-final-rms-at-the-replay-tail)
           :in-theory (union-theories (theory 'minimal-theory)
                       '(fq661-the-existing-replay-step-clock-is-an-admitted-step-clock
                         fq672-epoch-retirement-sample-is-the-observed-interval-end
                         fq468-terminal-tail-rms-input-controls))
           :do-not-induct t))
  :rule-classes nil)
