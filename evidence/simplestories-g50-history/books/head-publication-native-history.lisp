(in-package "SV")

(include-book "head-publication-native-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthm fq468-g50-head-shell-clock-also-qualifies-the-physical-tape
  (and (fq468-g50-head-tape-rails-fit k outs)
       (implies (fq468-g50-head-shell-clock-environment k envs outs)
                (fq468-g50-head-tape-environment k envs outs)))
  :hints (("Goal" :in-theory (e/d (fq468-g50-head-tape-rails-fit fq468-projection-tile-pin
                                  lhs-eval-zx 4vec-concat 4vec-zero-ext
                                  fq468-g50-head-shell-clock-environment fq468-g50-head-tape-environment)
                                 (lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))))
  :rule-classes nil)

(defun fq468-g50-head-publication-samples (n k winner envs outs)
  (if (zp n)
      t
    (and (fq468-g50-head-publication-sample winner k envs outs)
         (fq468-g50-head-publication-samples (1- n) (+ 2 k) winner envs outs))))

(local
 (defthm fq468-g50-head-publication-sample-establishes-the-clock-and-next-rank
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (shell (fq468-g50-head-publication-view)))
     (implies (and (natp winner) (< winner 4019) (natp slot) (< slot 2049) (natp k)
                   (fq468-g50-head-publication-sample winner k envs outs)
                   (fq468-head-publication-ranked winner slot shell k outs))
              (and (fq468-head-publication-clock winner slot shell k outs)
                   (fq468-head-publication-ranked winner slot shell (+ 2 k) outs))))
   :hints (("Goal"
            :use (fq468-g50-head-terminal-sample-establishes-the-publication-clock
                  fq468-g50-head-hold-sample-establishes-the-publication-clock
                  (:instance fq468-head-publication-history-retains-the-winner-and-counts-the-effects
                             (n 1) (shell (fq468-g50-head-publication-view))
                             (outs (fsm-eval envs initst (g50-candidate-board-fsm)))))
            :in-theory (e/d (fq468-g50-head-publication-sample fq468-g50-head-publication-input-sample
                             fq468-g50-head-publication-view
                             fq468-projection-tile-pin)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx fq468-g50-head-shell-live-clock
                             fq468-head-publication-clock fq468-head-publication-ranked
                             fq468-head-count-publication fq468-head-publication-rank))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-head-publication-samples-establish-the-ordered-window
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (shell (fq468-g50-head-publication-view)))
    (implies (and (natp n) (natp k) (natp winner) (< winner 4019) (natp slot) (< slot 2049)
                  (fq468-head-publication-ranked winner slot shell k outs)
                  (fq468-g50-head-publication-samples n k winner envs outs))
             (fq468-head-publication-window n k winner slot shell outs)))
  :hints (("Goal"
           :induct (fq468-g50-head-publication-samples n k winner envs
                                                      (fsm-eval envs initst (g50-candidate-board-fsm)))
           :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-g50-head-publication-sample
                               fq468-head-publication-ranked fq468-head-publication-clock))
          ("Subgoal *1/2" :use fq468-g50-head-publication-sample-establishes-the-clock-and-next-rank))
  :rule-classes nil)

(defthm fq468-g50-head-publication-retires-the-sole-committed-token
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (shell (fq468-g50-head-publication-view))
         (end (+ k (* 2 n)))
         (next (+ 2 end)))
    (implies (and (natp n) (natp k) (natp winner) (< winner 4019) (natp slot) (< slot 2049)
                  (equal (fq468-projection-tile-pin 'phase shell k outs) 21)
                  (fq468-head-publication-ranked winner slot shell k outs)
                  (fq468-g50-head-publication-samples n k winner envs outs)
                  (fq468-g50-head-publication-sample winner end envs outs)
                  (equal (fq468-projection-tile-pin 'phase shell end outs) 22)
                  (equal (fq468-projection-tile-pin 'token-ready shell end outs) 1))
             (and (equal (fq468-head-count-publication n k 'generated-commit shell outs) 1)
                  (equal (fq468-head-count-publication n k 'token-transfer shell outs) 0)
                  (equal (fq468-projection-tile-pin 'generated-commit shell end outs) 0)
                  (equal (fq468-projection-tile-pin 'token-transfer shell end outs) 1)
                  (equal (fq468-projection-tile-pin 'token shell end outs) winner)
                  (equal (fq468-projection-tile-pin 'phase shell next outs) 0)
                  (equal (fq468-projection-tile-pin 'tape-count shell next outs) (+ 1 slot))
                  (equal (fq468-head-tape-word slot shell next outs) winner))))
  :hints (("Goal"
           :use (fq468-g50-head-publication-samples-establish-the-ordered-window
                 (:instance fq468-head-publication-history-retains-the-winner-and-counts-the-effects
                            (shell (fq468-g50-head-publication-view))
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-g50-head-hold-sample-establishes-the-publication-clock (k (+ k (* 2 n)))))
           :in-theory (e/d (fq468-head-publication-ranked fq468-head-publication-rank
                            fq468-head-publication-clock)
                           (fsm-eval g50-candidate-board-fsm fq468-head-tape-word
                            fq468-g50-head-publication-sample fq468-head-publication-window
                            fq468-head-count-publication))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-g50-head-terminal-cancellation (k envs outs)
  (let* ((shell (fq468-head-shell-clock-fsm-output-map))
         (clear (fq468-projection-tile-pin 'clear-seen shell k outs))
         (fail (fq468-projection-tile-pin 'fail-seen shell k outs))
         (child (fq468-projection-tile-pin 'cf-seen shell k outs))
         (upstream (fq468-projection-tile-pin 'up-seen shell k outs)))
    (and (fq468-g50-head-shell-clock-environment k envs outs)
         (equal (fq468-projection-tile-pin 'phase-seen shell k outs) 21)
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'ds-seen shell k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'ws-seen shell k outs))
         (unsigned-byte-p 1 clear) (unsigned-byte-p 1 fail)
         (unsigned-byte-p 1 child) (unsigned-byte-p 1 upstream)
         (or (equal clear 1) (equal fail 1) (equal child 1) (equal upstream 1)))))

(defthm fq468-g50-head-cancellation-disables-admissions-after-a-live-terminal-prefix
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (shell (fq468-g50-head-publication-view))
         (end (+ k (* 2 n))))
    (implies (and (natp n) (natp k) (natp winner) (< winner 4019) (natp slot) (< slot 2049)
                  (equal (fq468-projection-tile-pin 'phase shell k outs) 21)
                  (equal (fq468-projection-tile-pin 'winner-seen shell k outs) 0)
                  (fq468-head-publication-ranked winner slot shell k outs)
                  (fq468-g50-head-publication-samples n k winner envs outs)
                  (fq468-g50-head-terminal-cancellation end envs outs))
             (and (equal (fq468-projection-tile-pin 'head-done-transfer shell end outs) 0)
                  (equal (fq468-projection-tile-pin 'winner-transfer shell end outs) 0)
                  (equal (fq468-projection-tile-pin 'generated-commit shell end outs) 0)
                  (equal (fq468-projection-tile-pin 'append-transfer shell end outs) 0)
                  (equal (fq468-projection-tile-pin 'token-valid shell end outs) 0))))
  :hints (("Goal"
           :use (fq468-g50-head-publication-samples-establish-the-ordered-window
                 (:instance fq468-head-live-terminal-prefix-cannot-have-two-retained-acks
                            (shell (fq468-g50-head-publication-view))
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-g50-head-canceled-terminal-clock-disables-tape-admissions
                            (base-cycle (+ k (* 2 n)))))
           :in-theory (e/d (fq468-g50-head-terminal-cancellation fq468-g50-head-shell-clock-environment
                            fq468-head-acks-await-a-terminal-transfer fq468-g50-head-publication-view
                            fq468-projection-tile-pin)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx
                            fq468-g50-head-publication-samples fq468-head-publication-window
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            fq468-head-shell-clock-fsm-constraints unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)
