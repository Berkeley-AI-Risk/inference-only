(in-package "SV")

(include-book "terminal-layer-five-committed-prefixes" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-committed-prefix-hold" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm fq468-terminal-prefix-link-exposes-the-cache-word-to-the-shell
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-terminal-prefix-link-clock k envs outs)
             (equal (fq468-terminal-prefix-pin 'prefixes-seen k outs)
                    (fq468-successor-kv-pin 'prefixes k outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-terminal-prefix-wire-carries-the-committed-cache-value (base-cycle k)))
           :in-theory (e/d (fq468-terminal-prefix-link-clock fq468-terminal-prefix-pin fq468-successor-kv-pin
                            fq468-outputs fq468-frame-buffer-pin (:e fq468-terminal-prefix-ports-fsm-output-map)
                            (:e fq468-successor-kv-commit-ports-fsm-output-map))
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            unsigned-byte-p nth nthcdr take lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-last-layer-commit-retains-all-six-prefixes-through-the-shell-check
  (let* ((outs (fq468-outputs envs initst))
         (published (+ 2 k))
         (check (+ published (* 2 wait)))
         (count (+ 1 position))
         (next-position (+ 2 check))
         (tape (fq468-terminal-layer-five-shell-pin 'tape-seen check outs)))
    (implies (and (natp k) (natp wait) (unsigned-byte-p 11 position)
                  (fq468-terminal-prefixes-match 5 (fq468-terminal-prefix-pin 'prefixes-seen k outs) count)
                  (fq468-terminal-prefix-link-clock k envs outs)
                  (fq468-terminal-prefix-link-clock published envs outs)
                  (fq468-terminal-prefix-link-clock check envs outs)
                  (fq468-terminal-layer-five-kv-acceptance-clock position k envs outs)
                  (fq468-terminal-layer-five-datapath-commit-clock position k envs outs)
                  (fq468-terminal-idle-cache-prefix-window wait published envs outs)
                  (fq468-terminal-shell-commit-writeback-clock check envs outs)
                  (equal (fq468-terminal-layer-five-shell-pin 'position-seen check outs) position))
             (and (fq468-terminal-prefixes-match 6 (fq468-terminal-prefix-pin 'prefixes-seen check outs) count)
                  (equal (fq468-terminal-layer-five-shell-pin 'committed-seen next-position outs) count)
                  (equal (fq468-terminal-layer-five-shell-pin 'fail-seen next-position outs) 0)
                  (equal (fq468-terminal-layer-five-shell-pin 'phase-seen next-position outs)
                         (if (< count tape) 1 11)))))
  :hints (("Goal"
           :use (fq468-g50-last-layer-commit-supplies-all-six-physical-prefixes-to-the-shell
                 (:instance fq468-terminal-prefix-link-exposes-the-cache-word-to-the-shell (k (+ 2 k)))
                 (:instance fq468-terminal-prefix-link-exposes-the-cache-word-to-the-shell
                   (k (+ (+ 2 k) (* 2 wait))))
                 (:instance fq468-g50-terminal-commit-prefixes-survive-the-qualified-idle-clocks (n wait) (k (+ 2 k)))
                 (:instance fq468-g50-shell-uses-the-six-committed-prefixes-to-replay-or-start-final-rms
                   (k (+ (+ 2 k) (* 2 wait)))))
           :in-theory (disable (tau-system) fq468-outputs fq468-terminal-prefixes-match
                               (:e fq468-terminal-prefixes-match) fq468-terminal-prefix-pin fq468-successor-kv-pin
                               fq468-terminal-layer-five-shell-pin fq468-terminal-prefix-link-clock
                               fq468-terminal-layer-five-kv-acceptance-clock fq468-terminal-layer-five-datapath-commit-clock
                               fq468-terminal-idle-cache-prefix-window fq468-terminal-shell-commit-writeback-clock unsigned-byte-p)
           :do-not-induct t))
  :rule-classes nil)
