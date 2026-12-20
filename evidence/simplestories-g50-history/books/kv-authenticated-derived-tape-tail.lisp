(in-package "SV")

(include-book "shell-busy-tape-invariant" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-authenticated-commit-to-final-rms" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-reference-epoch-boundary" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "uart-epoch-tape-publications" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthm fq565-shell-tape-count-probes-agree
   (let ((count (fq468-shell-tape-count-pin 'count-seen k outs)))
     (and (equal (fq468-tape-pin 'count-seen k outs) count)
          (equal (fq468-shell-prefix-pin 'tape-seen k outs) count)
          (equal (fq468-shell-prefix-pin 'next-tape k outs) count)
          (equal (fq468-terminal-layer-five-shell-pin 'tape-seen k outs) count)))
   :hints (("Goal"
            :in-theory (e/d (fq468-shell-tape-count-pin fq468-tape-pin fq468-shell-prefix-pin
                             fq468-terminal-layer-five-shell-pin fq468-frame-buffer-pin
                             (:e fq468-shell-tape-count-ports-fsm-output-map)
                             (:e fq468-first-tape-edge-fsm-output-map)
                             (:e fq468-shell-prefix-admission-ports-fsm-output-map)
                             (:e fq468-terminal-layer-five-shell-ports-fsm-output-map))
                            (lhs-eval-zx lhs-eval-zx-of-cons nth))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq565-g50-step-admission-keeps-the-physical-tape-count
   (let ((outs (fq468-outputs envs initst)))
     (implies (fq468-shell-prefix-replay-step-clock k envs outs)
              (equal (fq468-shell-prefix-pin 'next-tape (+ 2 k) outs)
                     (fq468-shell-prefix-pin 'tape-seen k outs))))
   :hints (("Goal"
            :use ((:instance fq468-g50-idle-shell-admits-append-or-step-using-its-actual-prefix
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
            :in-theory (e/d (fq468-shell-prefix-replay-step-clock fq468-shell-prefix-pin
                             fq468-clock fq468-outputs (:e fq468-shell-prefix-admission-ports-fsm-output-map))
                            ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                             nth nthcdr take unsigned-byte-p fq468-terminal-prefixes-match
                             (:e fq468-terminal-prefixes-match)
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                             (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
            :do-not-induct t))
   :rule-classes nil))

(defund fq565-epoch-step-admission-clock (events quiet epoch)
  (+ epoch (* 2 (fq468-epoch-publication-calendar-clocks events quiet))))

(defund fq565-epoch-step-tape-sample (events quiet epoch clocks)
  (+ 2 (fq565-epoch-step-admission-clock events quiet epoch) (* 2 clocks)))

; The calendar records prior framed APPENDs and generated commits in the
; same epoch. The current STEP and its live pipeline keep that tape fixed.
(defthm fq565-g50-epoch-publications-determine-the-live-step-tape-count
  (let* ((outs (fq468-outputs envs initst))
         (step (fq565-epoch-step-admission-clock events quiet epoch))
         (sample (fq565-epoch-step-tape-sample events quiet epoch clocks)))
    (implies (and (natp epoch) (natp clocks)
                  (equal (fq468-tape-pin 'count-seen epoch outs) 0)
                  (fq468-epoch-publication-calendar events quiet epoch envs outs)
                  (fq468-shell-prefix-replay-step-clock step envs outs)
                  (fq565-shell-live-pipeline-window clocks (+ 2 step) envs outs))
             (equal (fq468-terminal-layer-five-shell-pin 'tape-seen sample outs)
                    (len events))))
  :hints (("Goal"
           :use ((:instance fq468-g50-an-epoch-publishes-in-order-from-framed-appends-and-generated-commits
                   (k epoch) (tail quiet))
                 (:instance fq565-g50-step-admission-keeps-the-physical-tape-count
                   (k (fq565-epoch-step-admission-clock events quiet epoch)))
                 (:instance fq565-g50-the-live-shell-pipeline-retains-the-entry-tape-count
                   (n clocks) (k (+ 2 (fq565-epoch-step-admission-clock events quiet epoch))))
                 (:instance fq565-shell-tape-count-probes-agree
                   (k (fq565-epoch-step-admission-clock events quiet epoch))
                   (outs (fq468-outputs envs initst)))
                 (:instance fq565-shell-tape-count-probes-agree
                   (k (+ 2 (fq565-epoch-step-admission-clock events quiet epoch)))
                   (outs (fq468-outputs envs initst)))
                 (:instance fq565-shell-tape-count-probes-agree
                   (k (fq565-epoch-step-tape-sample events quiet epoch clocks))
                   (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq565-epoch-step-admission-clock fq565-epoch-step-tape-sample)
                            ((tau-system) fq468-outputs fq468-tape-pin fq468-shell-prefix-pin
                             fq468-shell-tape-count-pin fq468-terminal-layer-five-shell-pin
                             fq468-shell-prefix-replay-step-clock fq468-epoch-publication-calendar
                             fq468-epoch-publication-calendar-clocks fq565-shell-live-pipeline-window
                             fq468-shell-tape-publications fq468-index-epoch-publication-tokens
                             fq468-epoch-publication-tokens))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq565-sample-after-reset-is-natural
   (implies (natp reset) (natp (+ 2 reset)))
   :rule-classes nil))

(defthm fq565-g50-reset-epoch-publications-determine-replay-or-final-rms
  (let* ((outs (fq468-outputs envs initst))
         (epoch (+ 2 reset))
         (step (fq565-epoch-step-admission-clock events quiet epoch))
         (check (+ (fq468-kv-authenticated-commit-end calendar k) (* 2 wait)))
         (past (+ 1 position)))
    (implies (and (natp reset) (natp clocks)
                  (fq468-shell-committed-prefix-reset-clock reset envs outs)
                  (fq468-epoch-publication-calendar events quiet epoch envs outs)
                  (fq468-shell-prefix-replay-step-clock step envs outs)
                  (fq565-shell-live-pipeline-window clocks (+ 2 step) envs outs)
                  (equal check (fq565-epoch-step-tape-sample events quiet epoch clocks))
                  (fq468-kv-authenticated-terminal-shell-window calendar position k wait envs outs))
             (and (fq468-kv-calendar-publishes-modeled-words calendar 0 position envs outs)
                  (equal (fq468-terminal-layer-five-shell-pin 'committed-seen (+ 2 check) outs) past)
                  (equal (fq468-terminal-layer-five-shell-pin 'phase-seen (+ 2 check) outs)
                         (if (< past (len events)) 1 11)))))
  :hints (("Goal"
           :use (fq468-g50-sampled-reset-initializes-the-shared-reference-epoch
                 fq565-sample-after-reset-is-natural
                 (:instance fq565-g50-epoch-publications-determine-the-live-step-tape-count
                   (epoch (+ 2 reset)))
                 fq468-g50-six-modeled-cache-commits-supply-the-actual-shell-prefix-check)
           :in-theory (union-theories (theory 'minimal-theory) '(fq468-kv-authenticated-terminal-shell-window))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq565-g50-authenticated-cache-commits-qualify-final-rms-at-the-publication-tail
  (let* ((outs (fq468-outputs envs initst))
         (epoch (+ 2 reset))
         (step (fq565-epoch-step-admission-clock events quiet epoch))
         (check (+ (fq468-kv-authenticated-commit-end calendar k) (* 2 wait))))
    (implies (and (natp reset) (natp clocks)
                  (fq468-shell-committed-prefix-reset-clock reset envs outs)
                  (fq468-epoch-publication-calendar events quiet epoch envs outs)
                  (fq468-shell-prefix-replay-step-clock step envs outs)
                  (fq565-shell-live-pipeline-window clocks (+ 2 step) envs outs)
                  (equal check (fq565-epoch-step-tape-sample events quiet epoch clocks))
                  (equal (len events) (+ 1 position))
                  (fq468-kv-authenticated-terminal-shell-window calendar position k wait envs outs)
                  (natp frame-end) (natp commit-wait)
                  (equal check (+ frame-end (* 2 commit-wait)))
                  (fq468-terminal-layer-five-capture-hold-window (+ 2 commit-wait) frame-end envs outs)
                  (fq468-terminal-tail-rms-input-controls check envs outs))
             (and (fq468-kv-calendar-publishes-modeled-words calendar 0 position envs outs)
                  (fq468-terminal-captured-frame-start-clocks frame-end commit-wait envs outs))))
  :hints (("Goal"
           :use (fq468-g50-sampled-reset-initializes-the-shared-reference-epoch
                 fq565-sample-after-reset-is-natural
                 (:instance fq565-g50-epoch-publications-determine-the-live-step-tape-count
                   (epoch (+ 2 reset)))
                 fq468-g50-six-authenticated-cache-commits-qualify-final-rms-at-the-replay-tail)
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
