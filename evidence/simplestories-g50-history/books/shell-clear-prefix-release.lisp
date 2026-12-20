(in-package "SV")

(include-book "shell-clear-drain-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "shell-prefix-step-replay" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-shell-qualified-clear-pulse (k envs outs)
  (let ((phase (fq468-shell-prefix-pin 'phase-seen k outs))
        (locked (fq468-shell-prefix-pin 'locked-seen k outs))
        (committed (fq468-shell-prefix-pin 'committed-seen k outs))
        (prefixes (fq468-shell-prefix-pin 'prefixes-seen k outs)))
    (and (fq468-clock (fq468-shell-prefix-admission-ports-fsm-constraints) k envs outs)
         (equal (fq468-shell-prefix-pin 'reset-low-seen k outs) 1)
         (equal (fq468-shell-prefix-pin 'reset-rise-seen (+ 1 k) outs) 1)
         (equal (fq468-shell-prefix-pin 'reset-after-seen (+ 2 k) outs) 1)
         (equal (fq468-shell-prefix-pin 'clear-low-seen k outs) 1)
         (equal (fq468-shell-prefix-pin 'clear-rise-seen (+ 1 k) outs) 1)
         (equal (fq468-shell-prefix-pin 'fail-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'upstream-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'child-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'lock-fault-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'watchdog-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'private-fault-seen k outs) 0)
         (unsigned-byte-p 5 phase) (unsigned-byte-p 1 locked)
         (unsigned-byte-p 12 (fq468-shell-prefix-pin 'tape-seen k outs))
         (unsigned-byte-p 12 committed) (unsigned-byte-p 72 prefixes)
         (implies (and (equal phase 0) (equal locked 1))
                  (fq468-terminal-prefixes-match 6 prefixes committed)))))

(defthm fq468-g50-clear-pulse-opens-the-empty-prefix-drain
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-shell-qualified-clear-pulse k envs outs)
             (and (equal (fq468-shell-prefix-pin 'append-take k outs) 0)
                  (equal (fq468-shell-prefix-pin 'step-take k outs) 0)
                  (fq468-shell-empty-prefix-state 23 0 (+ 2 k) outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-shell-clear-invalidates-the-visible-tape-prefix-and-awaits-drain
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-shell-qualified-clear-pulse fq468-shell-prefix-pin fq468-shell-empty-prefix-state
                            fq468-shell-clear-drain-pin fq468-clock fq468-outputs)
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take unsigned-byte-p fq468-terminal-prefixes-match
                            (:e fq468-terminal-prefixes-match)
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-clear-and-service-drain-return-a-fresh-command-prefix
  (let* ((outs (fq468-outputs envs initst))
         (last (+ 2 k (* 2 stalls)))
         (released (+ 2 last)))
    (implies (and (natp k) (natp stalls) (fq468-shell-qualified-clear-pulse k envs outs)
                  (fq468-shell-clear-drain-history stalls (+ 2 k) envs outs)
                  (equal (fq468-shell-clear-drain-pin 'match-seen last outs) 1))
             (and (fq468-shell-empty-prefix-state 0 0 released outs)
                  (equal (fq468-shell-clear-drain-pin 'owner-seen released outs) 0))))
  :hints (("Goal"
           :use (fq468-g50-clear-pulse-opens-the-empty-prefix-drain
                 (:instance fq468-g50-clear-drain-reaches-the-empty-idle-prefix-after-the-last-service
                   (k (+ 2 k))))
           :in-theory (disable (tau-system) fq468-outputs fq468-shell-qualified-clear-pulse
                               fq468-shell-empty-prefix-state fq468-shell-clear-drain-history
                               fq468-shell-clear-drain-pin)
           :do-not-induct t))
  :rule-classes nil)
