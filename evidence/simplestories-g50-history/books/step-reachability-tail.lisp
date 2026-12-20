(in-package "SV")

(include-book "step-reachability-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "replay-tail" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

; The selected STEP can be any admission after reset. The entire suffix
; through the check uses the same envs and initst as the earlier clocks.
(defthm fq676-g50-any-reached-admission-supplies-the-authenticated-replay-decision
  (let* ((outs (fq468-outputs envs initst))
         (start (+ 2 step))
         (check (+ (fq468-kv-authenticated-commit-end calendar k) (* 2 wait)))
         (tape (fq468-terminal-layer-five-shell-pin 'tape-seen check outs))
         (phase (fq468-terminal-layer-five-shell-pin 'phase-seen (+ 2 check) outs)))
    (implies (and (natp step) (natp horizon)
                  (< (+ start (* 2 horizon)) (len envs))
                  (fq676-from-reset-p reset n step envs outs)
                  (fq661-shell-admitted-step-clock-p step envs outs)
                  (fq661-step-prefix-qualified-p horizon start envs outs)
                  (equal check (fq661-step-interval-end horizon start outs))
                  (fq468-kv-authenticated-terminal-shell-window calendar position k wait envs outs))
             (and (equal (fq676-pin 'phase-seen start outs) 1)
                  (or (equal phase 1) (equal phase 11))
                  (iff (equal phase 11) (equal tape (+ 1 position)))
                  (iff (equal phase 1) (< (+ 1 position) tape)))))
  :hints (("Goal"
           :use (fq676-g50-every-admitted-step-from-reset-enters-replay
                 fq672-g50-authenticated-replay-enters-final-rms-iff-the-tape-is-exhausted)
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)

; No publication schedule is needed to qualify the captured input.
; The physical start transfer identifies the exhausted branch.
(defthm fq676-g50-reached-step-at-the-replay-tail-supplies-final-rms
  (let* ((outs (fq468-outputs envs initst))
         (start (+ 2 step))
         (check (+ (fq468-kv-authenticated-commit-end calendar k) (* 2 wait))))
    (implies (and (natp step) (natp horizon)
                  (< (+ start (* 2 horizon)) (len envs))
                  (fq676-from-reset-p reset n step envs outs)
                  (fq661-shell-admitted-step-clock-p step envs outs)
                  (fq661-step-prefix-qualified-p horizon start envs outs)
                  (equal check (fq661-step-interval-end horizon start outs))
                  (fq468-kv-authenticated-terminal-shell-window calendar position k wait envs outs)
                  (natp frame-end) (natp commit-wait)
                  (equal check (+ frame-end (* 2 commit-wait)))
                  (fq468-terminal-layer-five-capture-hold-window (+ 2 commit-wait) frame-end envs outs)
                  (fq468-terminal-tail-rms-input-controls check envs outs)
                  (equal (fq468-projection-tile-pin 'start-transfer
                           (fq468-final-rms-input-edge-fsm-output-map) (+ 2 check) outs) 1))
             (and (equal (fq676-pin 'phase-seen start outs) 1)
                  (equal (fq468-terminal-layer-five-shell-pin 'tape-seen check outs)
                         (+ 1 position))
                  (fq468-kv-calendar-publishes-modeled-words calendar 0 position envs outs)
                  (fq468-terminal-captured-frame-start-clocks frame-end commit-wait envs outs))))
  :hints (("Goal"
           :use (fq676-g50-every-admitted-step-from-reset-enters-replay
                 fq672-g50-final-rms-start-transfer-iff-tape-count-is-position-plus-one
                 fq468-g50-six-authenticated-cache-commits-qualify-final-rms-at-the-replay-tail)
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(fq468-terminal-tail-rms-input-controls))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq676-calendar-sample-is-the-interval-end
   (equal (fq565-epoch-step-tape-sample events quiet epoch
            (fq661-step-interval-length horizon
               (+ 2 (fq565-epoch-step-admission-clock events quiet epoch)) outs))
          (fq661-step-interval-end horizon
             (+ 2 (fq565-epoch-step-admission-clock events quiet epoch)) outs))
   :hints (("Goal" :in-theory (enable fq565-epoch-step-tape-sample fq661-step-interval-end)))))

; A live publication calendar can start at a later empty tape observation.
; Board reset is still asserted at reset+2. The history covers the entire
; gap, the calendar and every intervening command before this admission.
(defthm fq676-g50-reached-step-after-a-live-empty-epoch-determines-publication-length
  (let* ((outs (fq468-outputs envs initst))
         (step (fq565-epoch-step-admission-clock events quiet epoch))
         (start (+ 2 step))
         (check (+ (fq468-kv-authenticated-commit-end calendar k) (* 2 wait)))
         (phase (fq468-terminal-layer-five-shell-pin 'phase-seen (+ 2 check) outs)))
    (implies (and (natp epoch) (< (+ 2 reset) epoch)
                  (natp step) (natp horizon) (< (+ start (* 2 horizon)) (len envs))
                  (fq676-from-reset-p reset n step envs outs)
                  (equal (fq468-tape-pin 'count-seen epoch outs) 0)
                  (fq468-epoch-publication-calendar events quiet epoch envs outs)
                  (fq661-shell-admitted-step-clock-p step envs outs)
                  (fq661-step-prefix-qualified-p horizon start envs outs)
                  (equal check (fq661-step-interval-end horizon start outs))
                  (fq468-kv-authenticated-terminal-shell-window calendar position k wait envs outs))
             (and (equal (fq468-terminal-layer-five-shell-pin 'tape-seen check outs) (len events))
                  (iff (equal phase 11) (equal (len events) (+ 1 position)))
                  (iff (equal phase 1) (< (+ 1 position) (len events))))))
  :hints (("Goal"
           :use ((:instance fq676-g50-every-admitted-step-from-reset-enters-replay
                            (step (fq565-epoch-step-admission-clock events quiet epoch)))
                 (:instance fq676-g50-any-reached-admission-supplies-the-authenticated-replay-decision
                            (step (fq565-epoch-step-admission-clock events quiet epoch)))
                 (:instance fq661-g50-admitted-step-derives-the-tape-window-to-its-first-exit
                            (step (fq565-epoch-step-admission-clock events quiet epoch)))
                 (:instance fq661-interval-length-is-natural
                            (k (+ 2 (fq565-epoch-step-admission-clock events quiet epoch)))
                            (outs (fq468-outputs envs initst)))
                 (:instance fq565-g50-epoch-publications-determine-the-live-step-tape-count
                            (clocks (fq661-step-interval-length horizon
                                      (+ 2 (fq565-epoch-step-admission-clock events quiet epoch))
                                      (fq468-outputs envs initst)))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(fq676-calendar-sample-is-the-interval-end))
           :do-not-induct t))
  :rule-classes nil)
