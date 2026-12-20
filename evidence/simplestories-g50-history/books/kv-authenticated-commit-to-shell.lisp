(in-package "SV")

(include-book "kv-authenticated-commit-calendar" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-layer-five-committed-prefixes" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund fq468-kv-authenticated-terminal-shell-window (calendar position k wait envs outs)
  (let* ((before (fq468-successor-kv-pin 'prefixes k outs))
         (published (fq468-kv-authenticated-commit-end calendar k))
         (check (+ published (* 2 wait))))
    (and (natp k) (natp published) (natp wait)
         (unsigned-byte-p 11 position) (unsigned-byte-p 72 before)
         (equal (len calendar) 6) (fq468-terminal-prefixes-match 6 before position)
         (fq468-kv-authenticated-commit-calendar calendar 0 position k envs outs)
         (fq468-kv-visible-prefix-clock published envs outs)
         (fq468-kv-noncommit-prefix-window wait published envs outs)
         (fq468-kv-visible-prefix-clock check envs outs)
         (fq468-terminal-prefix-link-clock check envs outs)
         (fq468-terminal-shell-commit-writeback-clock check envs outs)
         (equal (fq468-terminal-layer-five-shell-pin 'position-seen check outs) position))))

(local (defthm fq468-authenticated-terminal-cache-word-reaches-the-shell-pin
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
                            unsigned-byte-p nth nthcdr take
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-six-modeled-cache-commits-supply-the-actual-shell-prefix-check
  (let* ((outs (fq468-outputs envs initst))
         (before (fq468-successor-kv-pin 'prefixes k outs))
         (published (fq468-kv-authenticated-commit-end calendar k))
         (check (+ published (* 2 wait)))
         (after (+ 2 check))
         (count (+ 1 position))
         (tape (fq468-terminal-layer-five-shell-pin 'tape-seen check outs)))
    (implies (and (natp k) (natp published) (natp wait)
                  (unsigned-byte-p 11 position) (unsigned-byte-p 72 before)
                  (equal (len calendar) 6)
                  (fq468-terminal-prefixes-match 6 before position)
                  (fq468-kv-authenticated-commit-calendar calendar 0 position k envs outs)
                  (fq468-kv-visible-prefix-clock published envs outs)
                  (fq468-kv-noncommit-prefix-window wait published envs outs)
                  (fq468-kv-visible-prefix-clock check envs outs)
                  (fq468-terminal-prefix-link-clock check envs outs)
                  (fq468-terminal-shell-commit-writeback-clock check envs outs)
                  (equal (fq468-terminal-layer-five-shell-pin 'position-seen check outs) position))
             (and (fq468-kv-calendar-publishes-modeled-words calendar 0 position envs outs)
                  (fq468-terminal-prefixes-match 6 (fq468-terminal-prefix-pin 'prefixes-seen check outs) count)
                  (equal (fq468-terminal-layer-five-shell-pin 'committed-seen after outs) count)
                  (equal (fq468-terminal-layer-five-shell-pin 'fail-seen after outs) 0)
                  (equal (fq468-terminal-layer-five-shell-pin 'phase-seen after outs)
                         (if (< count tape) 1 11)))))
  :hints (("Goal"
           :use (fq468-g50-six-authenticated-cache-commits-publish-model-words-and-advance-all-prefixes
                 (:instance fq468-g50-visible-cache-prefixes-persist-between-qualified-noncommit-samples
                   (k (fq468-kv-authenticated-commit-end calendar k)) (n wait))
                 (:instance fq468-authenticated-terminal-cache-word-reaches-the-shell-pin
                   (k (+ (fq468-kv-authenticated-commit-end calendar k) (* 2 wait))))
                 (:instance fq468-g50-shell-uses-the-six-committed-prefixes-to-replay-or-start-final-rms
                   (k (+ (fq468-kv-authenticated-commit-end calendar k) (* 2 wait)))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
