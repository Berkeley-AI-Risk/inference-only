(in-package "SV")

(include-book "shell-prefix-admission-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "shell-tape-watched-replay" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-shell-prefix-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-shell-prefix-admission-ports-fsm-output-map))) (nth k outs)))

(defund fq468-shell-prefix-replay-step-clock (k envs outs)
  (let ((tape (fq468-shell-prefix-pin 'tape-seen k outs))
        (committed (fq468-shell-prefix-pin 'committed-seen k outs))
        (prefixes (fq468-shell-prefix-pin 'prefixes-seen k outs))
        (token (fq468-shell-prefix-pin 'token-seen k outs)))
    (and (fq468-clock (fq468-shell-prefix-admission-ports-fsm-constraints) k envs outs)
         (equal (fq468-shell-prefix-pin 'reset-low-seen k outs) 1)
         (equal (fq468-shell-prefix-pin 'reset-rise-seen (+ 1 k) outs) 1)
         (equal (fq468-shell-prefix-pin 'reset-after-seen (+ 2 k) outs) 1)
         (equal (fq468-shell-prefix-pin 'clear-low-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'clear-rise-seen (+ 1 k) outs) 0)
         (equal (fq468-shell-prefix-pin 'phase-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'owner-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'locked-seen k outs) 1)
         (equal (fq468-shell-prefix-pin 'fail-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'upstream-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'child-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'lock-fault-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'watchdog-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'private-fault-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'append-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'step-seen k outs) 1)
         (unsigned-byte-p 12 token) (< token 4019)
         (unsigned-byte-p 12 tape) (unsigned-byte-p 12 committed)
         (< committed tape) (<= tape 2048)
         (unsigned-byte-p 1 (fq468-shell-prefix-pin 'hidden-seen k outs))
         (unsigned-byte-p 12 (fq468-shell-prefix-pin 'position-seen k outs))
         (unsigned-byte-p 72 prefixes) (fq468-terminal-prefixes-match 6 prefixes committed))))

(defthm fq468-g50-public-step-enters-replay-at-the-actual-committed-prefix
  (let* ((outs (fq468-outputs envs initst))
         (slot (fq468-shell-prefix-pin 'committed-seen k outs))
         (after (+ 2 k)))
    (implies (and (fq468-shell-prefix-replay-step-clock k envs outs)
                  (fq468-clock (fq468-first-tape-edge-fsm-constraints) after envs outs))
             (and (equal (fq468-shell-prefix-pin 'step-take k outs) 1)
                  (equal (fq468-shell-prefix-pin 'append-take k outs) 0)
                  (fq468-tape-indexed-replay-clock slot after envs outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-idle-shell-admits-append-or-step-using-its-actual-prefix
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-shell-prefix-replay-step-clock fq468-shell-prefix-pin
                            fq468-tape-indexed-replay-clock fq468-tape-pin
                            fq468-clock fq468-outputs)
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take unsigned-byte-p fq468-terminal-prefixes-match
                            (:e fq468-terminal-prefixes-match)
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-public-step-replay-latches-the-token-at-its-committed-prefix
  (let* ((outs (fq468-outputs envs initst))
         (slot (fq468-shell-prefix-pin 'committed-seen k outs))
         (after (+ 2 k))
         (word (fq468-tape-watched-word slot after outs)))
    (implies (and (fq468-shell-prefix-replay-step-clock k envs outs)
                  (fq468-clock (fq468-first-tape-edge-fsm-constraints) after envs outs)
                  (integerp word))
             (and (equal (fq468-shell-prefix-pin 'step-take k outs) 1)
                  (equal (fq468-tape-pin 'read-token (+ 2 after) outs) word))))
  :hints (("Goal"
           :use (fq468-g50-public-step-enters-replay-at-the-actual-committed-prefix
                 (:instance fq468-g50-qualified-replay-latches-the-indexed-watched-tape-word
                   (slot (fq468-shell-prefix-pin 'committed-seen k (fq468-outputs envs initst)))
                   (k (+ 2 k))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
