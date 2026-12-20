(in-package "SV")

(include-book "shell-clear-drain-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "q-operand-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-shell-clear-drain-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-shell-clear-drain-ports-fsm-output-map))) (nth k outs)))

(defund fq468-shell-empty-prefix-state (phase fail k outs)
  (and (equal (fq468-shell-clear-drain-pin 'phase-seen k outs) phase)
       (equal (fq468-shell-clear-drain-pin 'fail-seen k outs) fail)
       (equal (fq468-shell-clear-drain-pin 'tape-seen k outs) 0)
       (equal (fq468-shell-clear-drain-pin 'committed-seen k outs) 0)
       (equal (fq468-shell-clear-drain-pin 'position-seen k outs) 0)
       (equal (fq468-shell-clear-drain-pin 'hidden-seen k outs) 0)))

(defund fq468-shell-clear-all-services-idle (k outs)
  (and (equal (fq468-shell-clear-drain-pin 'embedding-seen k outs) 0)
       (equal (fq468-shell-clear-drain-pin 'rms-seen k outs) 0)
       (equal (fq468-shell-clear-drain-pin 'head-seen k outs) 0)
       (equal (fq468-shell-clear-drain-pin 'layers-seen k outs) 0)))

(defund fq468-shell-clear-drain-live-clock (k envs outs)
  (and (fq468-clock (fq468-shell-clear-drain-ports-fsm-constraints) k envs outs)
       (equal (fq468-shell-clear-drain-pin 'reset-low-seen k outs) 1)
       (equal (fq468-shell-clear-drain-pin 'reset-rise-seen (+ 1 k) outs) 1)
       (equal (fq468-shell-clear-drain-pin 'reset-after-seen (+ 2 k) outs) 1)
       (equal (fq468-shell-clear-drain-pin 'clear-low-seen k outs) 0)
       (equal (fq468-shell-clear-drain-pin 'clear-rise-seen (+ 1 k) outs) 0)
       (equal (fq468-shell-clear-drain-pin 'upstream-seen k outs) 0)
       (equal (fq468-shell-clear-drain-pin 'child-seen k outs) 0)
       (equal (fq468-shell-clear-drain-pin 'lock-fault-seen k outs) 0)
       (equal (fq468-shell-clear-drain-pin 'watchdog-seen k outs) 0)
       (equal (fq468-shell-clear-drain-pin 'public-fault-seen k outs) 0)
       (equal (fq468-shell-clear-drain-pin 'private-fault-seen k outs) 0)
       (unsigned-byte-p 1 (fq468-shell-clear-drain-pin 'owner-seen k outs))
       (unsigned-byte-p 1 (fq468-shell-clear-drain-pin 'embedding-seen k outs))
       (unsigned-byte-p 1 (fq468-shell-clear-drain-pin 'rms-seen k outs))
       (unsigned-byte-p 1 (fq468-shell-clear-drain-pin 'head-seen k outs))
       (unsigned-byte-p 1 (fq468-shell-clear-drain-pin 'layers-seen k outs))
       (unsigned-byte-p 1 (fq468-shell-clear-drain-pin 'match-seen k outs))))

(defthm fq468-g50-qualified-clear-drain-preserves-the-empty-prefix-and-closes-public-transfers
  (let* ((outs (fq468-outputs envs initst))
         (drained (fq468-shell-clear-all-services-idle k outs))
         (match (equal (fq468-shell-clear-drain-pin 'match-seen k outs) 1))
         (after (+ 2 k)))
    (implies (and (fq468-shell-clear-drain-live-clock k envs outs)
                  (fq468-shell-empty-prefix-state 23 0 k outs))
             (and (equal (fq468-shell-clear-drain-pin 'append-ready k outs) 0)
                  (equal (fq468-shell-clear-drain-pin 'step-ready k outs) 0)
                  (equal (fq468-shell-clear-drain-pin 'token-valid k outs) 0)
                  (fq468-shell-empty-prefix-state
                   (if drained (if match 0 31) 23) (if (and drained (not match)) 1 0) after outs)
                  (implies (and drained match)
                           (equal (fq468-shell-clear-drain-pin 'owner-seen after outs) 0)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-shell-clear-drain-releases-an-empty-prefix-only-after-all-owners-retire
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-shell-clear-drain-live-clock fq468-shell-clear-all-services-idle
                            fq468-shell-empty-prefix-state fq468-shell-clear-drain-pin fq468-clock fq468-outputs)
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take unsigned-byte-p lhprobe-constraintlist-overridemux-eval
                            svex-envlists-ovtestsimilar (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-shell-clear-drain-history (stalls k envs outs)
  (and (fq468-shell-clear-drain-live-clock k envs outs)
       (if (zp stalls)
           (fq468-shell-clear-all-services-idle k outs)
         (and (not (fq468-shell-clear-all-services-idle k outs))
              (fq468-shell-clear-drain-history (1- stalls) (+ 2 k) envs outs)))))

(defthm fq468-g50-clear-drain-reaches-the-empty-idle-prefix-after-the-last-service
  (let* ((outs (fq468-outputs envs initst))
         (last (+ k (* 2 stalls)))
         (after (+ 2 last))
         (match (equal (fq468-shell-clear-drain-pin 'match-seen last outs) 1)))
    (implies (and (natp k) (natp stalls)
                  (fq468-shell-empty-prefix-state 23 0 k outs)
                  (fq468-shell-clear-drain-history stalls k envs outs))
             (and (fq468-shell-empty-prefix-state (if match 0 31) (if match 0 1) after outs)
                  (implies match (equal (fq468-shell-clear-drain-pin 'owner-seen after outs) 0)))))
  :hints (("Goal"
           :induct (fq468-shell-clear-drain-history stalls k envs (fq468-outputs envs initst))
           :in-theory (disable (tau-system) fq468-outputs fq468-shell-clear-drain-live-clock
                               fq468-shell-clear-all-services-idle fq468-shell-empty-prefix-state
                               fq468-shell-clear-drain-pin)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/1"
           :use fq468-g50-qualified-clear-drain-preserves-the-empty-prefix-and-closes-public-transfers
           :do-not-induct t)
          ("Subgoal *1/2"
           :use fq468-g50-qualified-clear-drain-preserves-the-empty-prefix-and-closes-public-transfers
           :do-not-induct t))
  :rule-classes nil)
