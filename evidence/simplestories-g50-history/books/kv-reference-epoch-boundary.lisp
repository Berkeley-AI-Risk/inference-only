(in-package "SV")

(include-book "kv-epoch-publication-extension" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "shell-committed-prefix-reset" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "uart-clear-frame-shell" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "shell-current-epoch-step-replay" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

(local (defthm fq468-epoch-start-tape-count-observes-the-shell-prefix-register
  (and (equal (fq468-tape-pin 'count-seen k outs)
              (fq468-shell-prefix-pin 'tape-seen k outs))
       (equal (fq468-tape-pin 'count-seen k outs)
              (fq468-shell-clear-drain-pin 'tape-seen k outs)))
  :hints (("Goal"
           :in-theory (e/d (fq468-tape-pin fq468-shell-prefix-pin fq468-shell-clear-drain-pin
                            (:e fq468-first-tape-edge-fsm-output-map)
                            (:e fq468-shell-prefix-admission-ports-fsm-output-map)
                            (:e fq468-shell-clear-drain-ports-fsm-output-map))
                           (lhs-eval-zx lhs-eval-zx-of-cons nth))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-sampled-reset-initializes-the-shared-reference-epoch
  (let* ((outs (fq468-outputs envs initst))
         (epoch (+ 2 reset))
         (context (fq468-kv-reference-epoch-context nil nil nil epoch epoch image)))
    (implies (and (natp reset)
                  (fq468-shell-committed-prefix-reset-clock reset envs outs))
             (and (equal (fq468-shell-prefix-pin 'committed-seen epoch outs) 0)
                  (equal (fq468-tape-pin 'count-seen epoch outs) 0)
                  (fq468-kv-qualified-reference-epoch-context context nil image envs outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-sampled-board-reset-starts-an-empty-committed-prefix (k reset))
                 (:instance fq468-epoch-start-tape-count-observes-the-shell-prefix-register
                   (k (+ 2 reset)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-empty-reference-epoch-context-has-no-prior-steps-or-stage-frames
                   (epoch (+ 2 reset)) (frontier (+ 2 reset)) (outs (fq468-outputs envs initst))))
           :in-theory (disable (tau-system) fq468-outputs fq468-shell-committed-prefix-reset-clock
                               fq468-shell-prefix-pin fq468-tape-pin)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-uart-clear-and-service-drain-initialize-a-fresh-reference-epoch
  (let* ((outs (fq468-outputs envs initst))
         (pulse (+ 2 frame))
         (last (+ 2 pulse (* 2 stalls)))
         (epoch (+ 2 last))
         (context (fq468-kv-reference-epoch-context nil nil nil epoch epoch image)))
    (implies (and (natp frame) (natp stalls)
                  (fq468-uart-clear-pulse-clock frame envs outs)
                  (fq468-shell-clear-drain-history stalls (+ 2 pulse) envs outs)
                  (equal (fq468-shell-clear-drain-pin 'match-seen last outs) 1))
             (and (equal (fq468-shell-clear-drain-pin 'committed-seen epoch outs) 0)
                  (equal (fq468-tape-pin 'count-seen epoch outs) 0)
                  (equal (fq468-shell-clear-drain-pin 'owner-seen epoch outs) 0)
                  (fq468-kv-qualified-reference-epoch-context context nil image envs outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-uart-clear-frame-and-service-drain-release-a-fresh-command-prefix (k frame))
                 (:instance fq468-epoch-start-tape-count-observes-the-shell-prefix-register
                   (k (+ 2 (+ 2 (+ 2 frame) (* 2 stalls)))) (outs (fq468-outputs envs initst)))
                 (:instance fq468-empty-reference-epoch-context-has-no-prior-steps-or-stage-frames
                   (epoch (+ 2 (+ 2 (+ 2 frame) (* 2 stalls))))
                   (frontier (+ 2 (+ 2 (+ 2 frame) (* 2 stalls)))) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-shell-empty-prefix-state)
                           ((tau-system) fq468-outputs fq468-uart-clear-pulse-clock
                            fq468-shell-clear-drain-history fq468-shell-clear-drain-pin fq468-tape-pin))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-g50-publication-frontier-counts-the-completed-physical-positions
  (let* ((outs (fq468-outputs envs initst))
         (end (fq468-kv-epoch-publication-end witnesses frontier)))
    (implies (and (consp witnesses) (natp position)
                  (fq468-kv-epoch-position-publication-history witnesses position epoch frontier envs outs))
             (and (equal (fq468-terminal-layer-five-shell-pin 'committed-seen end outs)
                         (+ position (len witnesses)))
                  (equal (fq468-terminal-layer-five-shell-pin 'fail-seen end outs) 0))))
  :hints (("Goal"
           :induct (fq468-kv-epoch-position-publication-history
                    witnesses position epoch frontier envs (fq468-outputs envs initst))
           :in-theory (e/d (fq468-kv-epoch-position-publication-history fq468-kv-epoch-publication-end
                            acl2::nth-when-zp (:e zp))
                           ((tau-system) fq468-outputs fq468-kv-epoch-position-publication-window
                            fq468-kv-epoch-replay-check fq468-terminal-layer-five-shell-pin))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :cases ((consp (cdr witnesses)))
           :use ((:instance fq468-g50-indexed-epoch-publication-commits-before-replay-or-final-rms
                   (base position) (slot 0)))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-shared-epoch-frontier-has-the-reference-prefix-commit-count
  (let* ((outs (fq468-outputs envs initst))
         (witnesses (cdr (assoc-eq :prior-steps context)))
         (end (fq468-kv-epoch-publication-end witnesses (cdr (assoc-eq :frontier context)))))
    (implies (and (consp witnesses)
                  (fq468-kv-qualified-reference-epoch-context context tokens image envs outs))
             (and (equal (fq468-terminal-layer-five-shell-pin 'committed-seen end outs) (len tokens))
                  (equal (fq468-terminal-layer-five-shell-pin 'fail-seen end outs) 0))))
  :hints (("Goal"
           :use ((:instance fq468-g50-publication-frontier-counts-the-completed-physical-positions
                   (position 0) (witnesses (cdr (assoc-eq :prior-steps context)))
                   (epoch (cdr (assoc-eq :tape-epoch context))) (frontier (cdr (assoc-eq :frontier context))))
                 (:instance fq468-modeled-epoch-publications-have-one-witness-per-completed-token
                   (witnesses (cdr (assoc-eq :prior-steps context)))
                   (stages (cdr (assoc-eq :published-layer-stages context)))
                   (outs (fq468-outputs envs initst))))
           :in-theory (union-theories (theory 'minimal-theory)
                         '(fq468-kv-qualified-reference-epoch-context
                           acl2::commutativity-of-+ acl2::unicity-of-0 (:definition fix)
                           (:type-prescription len) (:e natp)))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-epoch-publication-and-step-observe-the-same-committed-count
  (equal (fq468-terminal-layer-five-shell-pin 'committed-seen k outs)
         (fq468-shell-prefix-pin 'committed-seen k outs))
  :hints (("Goal"
           :in-theory (e/d (fq468-terminal-layer-five-shell-pin fq468-frame-buffer-pin fq468-shell-prefix-pin
                            (:e fq468-terminal-layer-five-shell-ports-fsm-output-map)
                            (:e fq468-shell-prefix-admission-ports-fsm-output-map))
                           (lhs-eval-zx lhs-eval-zx-of-cons nth))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-step-after-epoch-publications-latches-the-next-reference-position
  (let* ((outs (fq468-outputs envs initst))
         (witnesses (cdr (assoc-eq :prior-steps context)))
         (epoch (cdr (assoc-eq :tape-epoch context)))
         (frontier (fq468-kv-epoch-publication-end witnesses (cdr (assoc-eq :frontier context))))
         (step (+ frontier (* 2 gap)))
         (read (+ 2 step))
         (word (fq468-shell-visible-tape-model-word (+ 1 wait) (len tokens) epoch envs outs nil)))
    (implies (and (consp witnesses)
                  (fq468-kv-qualified-reference-epoch-context context tokens image envs outs)
                  (natp frontier) (natp gap) (natp wait)
                  (equal step (+ epoch (* 2 wait)))
                  (equal (fq468-tape-pin 'count-seen epoch outs) 0)
                  (fq468-shell-committed-prefix-window gap frontier envs outs)
                  (equal (fq468-shell-position-commits gap frontier outs) 0)
                  (fq468-shell-live-tape-window (+ 1 wait) epoch envs outs)
                  (fq468-shell-prefix-replay-step-clock step envs outs)
                  (fq468-clock (fq468-first-tape-edge-fsm-constraints) read envs outs))
             (and (equal (fq468-shell-prefix-pin 'committed-seen step outs) (len tokens))
                  (equal (fq468-shell-prefix-pin 'step-take step outs) 1)
                  (unsigned-byte-p 12 word) (< word 4019)
                  (equal (fq468-tape-pin 'read-token (+ 2 read) outs) word))))
  :hints (("Goal"
           :use (fq468-g50-shared-epoch-frontier-has-the-reference-prefix-commit-count
                 (:instance fq468-epoch-publication-and-step-observe-the-same-committed-count
                   (k (fq468-kv-epoch-publication-end
                       (cdr (assoc-eq :prior-steps context)) (cdr (assoc-eq :frontier context))))
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-qualified-shell-history-advances-the-prefix-by-the-actual-commits
                   (n gap) (k (fq468-kv-epoch-publication-end
                              (cdr (assoc-eq :prior-steps context)) (cdr (assoc-eq :frontier context)))))
                 (:instance fq468-g50-step-replays-a-legal-token-promoted-in-its-current-epoch
                   (epoch (cdr (assoc-eq :tape-epoch context)))))
           :in-theory (e/d (fq468-kv-qualified-reference-epoch-context)
                           ((tau-system) fq468-kv-epoch-publication-end fq468-outputs
                            fq468-terminal-layer-five-shell-pin fq468-shell-prefix-pin fq468-tape-pin
                            fq468-shell-committed-prefix-window fq468-shell-position-commits
                            fq468-shell-live-tape-window fq468-shell-visible-tape-model-word
                            fq468-shell-prefix-replay-step-clock fq468-clock unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)
