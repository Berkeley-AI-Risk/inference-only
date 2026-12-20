(in-package "SV")

(include-book "step-tape-interval" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-authenticated-derived-tape-tail" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthm fq661-tape-retirement-and-admission-probes-name-the-same-count
   (let ((count (fq468-shell-tape-count-pin 'count-seen k outs)))
     (and (equal (fq468-shell-prefix-pin 'tape-seen k outs) count)
          (equal (fq468-shell-prefix-pin 'next-tape k outs) count)
          (equal (fq468-terminal-layer-five-shell-pin 'tape-seen k outs) count)))
   :hints (("Goal"
            :in-theory (e/d (fq468-shell-tape-count-pin fq468-shell-prefix-pin
                             fq468-terminal-layer-five-shell-pin fq468-frame-buffer-pin
                             (:e fq468-shell-tape-count-ports-fsm-output-map)
                             (:e fq468-shell-prefix-admission-ports-fsm-output-map)
                             (:e fq468-terminal-layer-five-shell-ports-fsm-output-map))
                            (lhs-eval-zx lhs-eval-zx-of-cons nth))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq661-g50-the-physical-retirement-count-is-the-admitted-step-entry-count
  (let* ((outs (fq468-outputs envs initst))
         (start (+ 2 step))
         (sample (fq661-step-interval-end horizon start outs)))
    (implies (and (natp step) (natp horizon)
                  (< (+ start (* 2 horizon)) (len envs))
                  (fq661-shell-admitted-step-clock-p step envs outs)
                  (fq661-step-prefix-qualified-p horizon start envs outs))
             (equal (fq468-terminal-layer-five-shell-pin 'tape-seen sample outs)
                    (fq468-shell-prefix-pin 'tape-seen step outs))))
  :hints (("Goal"
           :use (fq661-g50-admitted-step-derives-the-tape-window-to-its-first-exit
                 fq661-g50-an-admitted-step-enters-the-pipeline-with-the-entry-count
                 (:instance fq661-tape-retirement-and-admission-probes-name-the-same-count
                            (k step) (outs (fq468-outputs envs initst)))
                 (:instance fq661-tape-retirement-and-admission-probes-name-the-same-count
                            (k (+ 2 step)) (outs (fq468-outputs envs initst)))
                 (:instance fq661-tape-retirement-and-admission-probes-name-the-same-count
                            (k (fq661-step-interval-end horizon (+ 2 step)
                                                         (fq468-outputs envs initst)))
                            (outs (fq468-outputs envs initst))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq661-g50-any-retirement-sample-in-the-interval-has-the-entry-count
  (let* ((outs (fq468-outputs envs initst))
         (start (+ 2 step))
         (sample (+ start (* 2 offset))))
    (implies (and (natp step) (natp horizon) (natp offset)
                  (< (+ start (* 2 horizon)) (len envs))
                  (fq661-shell-admitted-step-clock-p step envs outs)
                  (fq661-step-prefix-qualified-p horizon start envs outs)
                  (<= offset (fq661-step-interval-length horizon start outs)))
             (equal (fq468-terminal-layer-five-shell-pin 'tape-seen sample outs)
                    (fq468-shell-prefix-pin 'tape-seen step outs))))
  :hints (("Goal"
           :use ((:instance fq661-any-index-in-the-step-interval-has-a-qualified-shorter-cut
                            (k (+ 2 step)) (outs (fq468-outputs envs initst)))
                 (:instance fq661-step-cut-is-bounded
                            (k (+ 2 step)) (outs (fq468-outputs envs initst)))
                 (:instance fq661-g50-the-physical-retirement-count-is-the-admitted-step-entry-count
                            (horizon offset)))
           :in-theory (e/d (fq661-step-interval-end)
                           ((tau-system) fq468-outputs fq661-step-interval-length
                            fq661-step-prefix-qualified-p))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq661-epoch-retirement-sample-is-the-observed-interval-end
   (equal (fq565-epoch-step-tape-sample events quiet epoch
            (fq661-step-interval-length horizon
               (+ 2 (fq565-epoch-step-admission-clock events quiet epoch)) outs))
          (fq661-step-interval-end horizon
             (+ 2 (fq565-epoch-step-admission-clock events quiet epoch)) outs))
   :hints (("Goal" :in-theory (enable fq565-epoch-step-tape-sample fq661-step-interval-end)))))

(local
 (defthm fq661-after-the-reset-edge-is-a-natural-sample
   (implies (natp reset) (natp (+ 2 reset)))
   :rule-classes nil))

; The authenticated commit consumer observes the original retirement test.
; Comparing that sample with the bounded interval end uses one envs/initst.
(defthm fq661-g50-the-derived-step-interval-qualifies-the-replay-or-rms-decision
  (let* ((outs (fq468-outputs envs initst))
         (epoch (+ 2 reset))
         (step (fq565-epoch-step-admission-clock events quiet epoch))
         (start (+ 2 step))
         (check (+ (fq468-kv-authenticated-commit-end calendar k) (* 2 wait)))
         (past (+ 1 position)))
    (implies (and (natp reset) (natp step) (natp horizon)
                  (< (+ start (* 2 horizon)) (len envs))
                  (fq468-shell-committed-prefix-reset-clock reset envs outs)
                  (fq468-epoch-publication-calendar events quiet epoch envs outs)
                  (fq468-shell-prefix-replay-step-clock step envs outs)
                  (fq661-step-prefix-qualified-p horizon start envs outs)
                  (equal check (fq661-step-interval-end horizon start outs))
                  (fq468-kv-authenticated-terminal-shell-window calendar position k wait envs outs))
             (and (fq468-kv-calendar-publishes-modeled-words calendar 0 position envs outs)
                  (equal (fq468-terminal-layer-five-shell-pin 'committed-seen (+ 2 check) outs) past)
                  (equal (fq468-terminal-layer-five-shell-pin 'phase-seen (+ 2 check) outs)
                         (if (< past (len events)) 1 11)))))
  :hints (("Goal"
           :use ((:instance fq661-g50-admitted-step-derives-the-tape-window-to-its-first-exit
                          (step (fq565-epoch-step-admission-clock events quiet (+ 2 reset))))
                 (:instance fq661-interval-length-is-natural
                            (k (+ 2 (fq565-epoch-step-admission-clock events quiet (+ 2 reset))))
                            (outs (fq468-outputs envs initst)))
                 (:instance fq565-g50-reset-epoch-publications-determine-replay-or-final-rms
                            (clocks (fq661-step-interval-length horizon
                                      (+ 2 (fq565-epoch-step-admission-clock events quiet (+ 2 reset)))
                                      (fq468-outputs envs initst)))))
           :in-theory (union-theories (theory 'minimal-theory)
                       '(fq661-the-existing-replay-step-clock-is-an-admitted-step-clock
                         fq661-epoch-retirement-sample-is-the-observed-interval-end))
           :do-not-induct t))
  :rule-classes nil)

; Exhausting the admitted tape is independent of its preservation.
(defthm fq661-g50-the-derived-step-interval-qualifies-final-rms-at-the-replay-tail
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
                  (equal (len events) (+ 1 position))
                  (fq468-kv-authenticated-terminal-shell-window calendar position k wait envs outs)
                  (natp frame-end) (natp commit-wait)
                  (equal check (+ frame-end (* 2 commit-wait)))
                  (fq468-terminal-layer-five-capture-hold-window (+ 2 commit-wait) frame-end envs outs)
                  (fq468-terminal-tail-rms-input-controls check envs outs))
             (and (fq468-kv-calendar-publishes-modeled-words calendar 0 position envs outs)
                  (fq468-terminal-captured-frame-start-clocks frame-end commit-wait envs outs)
                  (equal (fq468-terminal-layer-five-shell-pin 'tape-seen check outs)
                         (+ 1 position)))))
  :hints (("Goal"
           :use ((:instance fq661-g50-admitted-step-derives-the-tape-window-to-its-first-exit
                          (step (fq565-epoch-step-admission-clock events quiet (+ 2 reset))))
                 (:instance fq661-interval-length-is-natural
                            (k (+ 2 (fq565-epoch-step-admission-clock events quiet (+ 2 reset))))
                            (outs (fq468-outputs envs initst)))
                 fq661-after-the-reset-edge-is-a-natural-sample
                 (:instance fq468-g50-sampled-reset-initializes-the-shared-reference-epoch
                            (reset reset))
                 (:instance fq565-g50-epoch-publications-determine-the-live-step-tape-count
                            (epoch (+ 2 reset))
                            (clocks (fq661-step-interval-length horizon
                                      (+ 2 (fq565-epoch-step-admission-clock events quiet (+ 2 reset)))
                                      (fq468-outputs envs initst))))
                 (:instance fq565-g50-authenticated-cache-commits-qualify-final-rms-at-the-publication-tail
                            (clocks (fq661-step-interval-length horizon
                                      (+ 2 (fq565-epoch-step-admission-clock events quiet (+ 2 reset)))
                                      (fq468-outputs envs initst)))))
           :in-theory (union-theories (theory 'minimal-theory)
                       '(fq661-the-existing-replay-step-clock-is-an-admitted-step-clock
                         fq661-epoch-retirement-sample-is-the-observed-interval-end))
           :do-not-induct t))
  :rule-classes nil)
