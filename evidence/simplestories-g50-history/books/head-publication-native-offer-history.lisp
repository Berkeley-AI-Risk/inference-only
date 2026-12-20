(in-package "SV")

(include-book "head-publication-native-offer" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun fq468-g50-head-publication-input-samples (n k envs outs)
  (if (zp n)
      t
    (and (fq468-g50-head-publication-input-sample k envs outs)
         (fq468-g50-head-publication-input-samples (1- n) (+ 2 k) envs outs))))

(local
 (defund fq468-head-awaits-first-winner (shell k outs)
   (and (equal (fq468-projection-tile-pin 'phase shell k outs) 21)
        (equal (fq468-projection-tile-pin 'winner-seen shell k outs) 0))))

(local
 (defund fq468-head-accepted-winner-is-closed (shell k outs)
   (implies (equal (fq468-projection-tile-pin 'phase shell k outs) 21)
            (equal (fq468-projection-tile-pin 'winner-seen shell k outs) 1))))

(local
 (defthm fq468-head-ordered-clock-preserves-winner-admission-state
   (let ((next (+ 2 k))
         (take (equal (fq468-projection-tile-pin 'winner-transfer shell k outs) 1)))
     (implies (fq468-head-publication-clock winner slot shell k outs)
              (and (implies (and (fq468-head-awaits-first-winner shell k outs) (not take))
                            (fq468-head-awaits-first-winner shell next outs))
                   (implies (or take (fq468-head-accepted-winner-is-closed shell k outs))
                            (fq468-head-accepted-winner-is-closed shell next outs)))))
   :hints (("Goal" :in-theory (enable fq468-head-publication-clock fq468-head-awaits-first-winner
                                      fq468-head-accepted-winner-is-closed)
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-head-native-offer-sample-inherits-the-next-rank
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (shell (fq468-g50-head-publication-view)))
     (implies (and (natp k) (natp slot) (< slot 2049) (natp winner) (< winner 4019)
                   (fq468-head-publication-ranked winner slot shell k outs)
                   (fq468-g50-head-publication-sample winner k envs outs))
              (and (fq468-head-publication-clock winner slot shell k outs)
                   (fq468-head-publication-ranked winner slot shell (+ 2 k) outs))))
   :hints (("Goal"
            :use ((:instance fq468-g50-head-publication-samples-establish-the-ordered-window (n 1))
                  (:instance fq468-head-publication-history-retains-the-winner-and-counts-the-effects
                             (n 1) (shell (fq468-g50-head-publication-view))
                             (outs (fsm-eval envs initst (g50-candidate-board-fsm)))))
            :expand ((fq468-g50-head-publication-samples 1 k winner envs
                                                          (fsm-eval envs initst (g50-candidate-board-fsm))))
            :in-theory (e/d (fq468-g50-head-publication-samples)
                            (fsm-eval g50-candidate-board-fsm fq468-head-count-publication
                             fq468-head-publication-ranked fq468-head-publication-clock
                             fq468-g50-head-publication-sample))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-head-terminal-rank-fits-the-tape-count-register
   (let ((shell (fq468-g50-head-publication-view)))
     (implies (and (natp slot) (< slot 2049)
                   (equal (fq468-projection-tile-pin 'phase shell k outs) 21)
                   (fq468-head-publication-ranked winner slot shell k outs))
              (unsigned-byte-p 12 (fq468-projection-tile-pin 'tape-count shell k outs))))
   :hints (("Goal" :in-theory (enable fq468-head-publication-ranked unsigned-byte-p integer-range-p)))
   :rule-classes nil))

(local
 (defthm fq468-head-scan-input-prepares-a-clock-without-a-winner-offer
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (argmax (fq468-g50-head-argmax-clock-view)))
     (implies (and (fq468-g50-head-publication-input-sample k envs outs)
                   (fq468-head-selector-clock argmax k outs))
              (and (not (fq468-g50-head-publication-needs-winner k outs))
                   (fq468-g50-head-publication-sample winner k envs outs))))
   :hints (("Goal"
            :use fq468-g50-head-scan-clocks-cannot-offer-a-winner-to-the-shell
            :in-theory (e/d (fq468-g50-head-publication-input-sample fq468-g50-head-shell-live-clock
                             fq468-g50-head-publication-needs-winner fq468-g50-head-publication-sample)
                            (fsm-eval g50-candidate-board-fsm fq468-head-selector-clock
                             fq468-g50-head-shell-clock-environment))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-head-scan-clock-advances-the-shell-still-awaiting-a-winner
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (shell (fq468-g50-head-publication-view))
          (argmax (fq468-g50-head-argmax-clock-view)))
     (implies (and (natp k) (natp slot) (< slot 2049) (natp winner) (< winner 4019)
                   (fq468-g50-head-publication-input-sample k envs outs)
                   (fq468-head-selector-clock argmax k outs)
                   (fq468-head-awaits-first-winner shell k outs)
                   (fq468-head-publication-ranked winner slot shell k outs))
              (and (not (fq468-g50-head-publication-needs-winner k outs))
                   (fq468-head-awaits-first-winner shell (+ 2 k) outs)
                   (fq468-head-publication-ranked winner slot shell (+ 2 k) outs))))
   :hints (("Goal"
            :use (fq468-head-scan-input-prepares-a-clock-without-a-winner-offer
                  fq468-g50-head-terminal-winner-transfer-is-the-eligible-offer
                  fq468-head-native-offer-sample-inherits-the-next-rank
                  (:instance fq468-head-terminal-rank-fits-the-tape-count-register
                             (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                  (:instance fq468-head-ordered-clock-preserves-winner-admission-state
                             (shell (fq468-g50-head-publication-view))
                             (outs (fsm-eval envs initst (g50-candidate-board-fsm)))))
            :in-theory (e/d (fq468-head-awaits-first-winner)
                            (fsm-eval g50-candidate-board-fsm fq468-head-selector-clock
                             fq468-g50-head-publication-input-sample fq468-g50-head-publication-sample
                             fq468-head-publication-ranked fq468-head-publication-clock))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-head-selector-prefix-preserves-the-shell-wait-for-its-first-winner
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (shell (fq468-g50-head-publication-view))
          (argmax (fq468-g50-head-argmax-clock-view))
          (end (+ k (* 2 n))))
     (implies (and (natp n) (natp k) (natp slot) (< slot 2049) (natp winner) (< winner 4019)
                   (fq468-g50-head-publication-input-samples n k envs outs)
                   (fq468-head-selector-window n k argmax outs)
                   (fq468-head-awaits-first-winner shell k outs)
                   (fq468-head-publication-ranked winner slot shell k outs))
              (and (fq468-g50-head-publication-input-history n k offer envs outs)
                   (fq468-head-awaits-first-winner shell end outs)
                   (fq468-head-publication-ranked winner slot shell end outs))))
   :hints (("Goal" :induct (fq468-g50-head-publication-input-samples
                            n k envs (fsm-eval envs initst (g50-candidate-board-fsm)))
            :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-head-selector-window
                                fq468-g50-head-publication-input-sample fq468-head-publication-ranked
                                fq468-g50-head-publication-needs-winner))
           ("Subgoal *1/2"
            :use (fq468-head-scan-clock-advances-the-shell-still-awaiting-a-winner
                  (:instance fq468-head-selector-window-suffix (n (1- n)) (skip 1)
                             (argmax (fq468-g50-head-argmax-clock-view))
                             (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                  (:instance fq468-head-selector-window-starts-with-a-scan-clock
                             (argmax (fq468-g50-head-argmax-clock-view))
                             (outs (fsm-eval envs initst (g50-candidate-board-fsm)))))))
   :rule-classes nil))

(local
 (defthm fq468-head-sample-with-owned-winner-needs-no-further-offer
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (shell (fq468-g50-head-publication-view)))
     (implies (and (natp k) (natp slot) (< slot 2049) (natp winner) (< winner 4019)
                   (fq468-g50-head-publication-input-sample k envs outs)
                   (fq468-head-accepted-winner-is-closed shell k outs)
                   (fq468-head-publication-ranked winner slot shell k outs))
              (and (not (fq468-g50-head-publication-needs-winner k outs))
                   (fq468-head-accepted-winner-is-closed shell (+ 2 k) outs)
                   (fq468-head-publication-ranked winner slot shell (+ 2 k) outs))))
   :hints (("Goal"
            :use (fq468-head-native-offer-sample-inherits-the-next-rank
                  (:instance fq468-head-ordered-clock-preserves-winner-admission-state
                             (shell (fq468-g50-head-publication-view))
                             (outs (fsm-eval envs initst (g50-candidate-board-fsm)))))
            :in-theory (e/d (fq468-head-accepted-winner-is-closed fq468-g50-head-publication-needs-winner
                             fq468-g50-head-publication-sample fq468-g50-head-publication-view
                             fq468-projection-tile-pin)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx
                             fq468-g50-head-publication-input-sample fq468-head-publication-ranked
                             fq468-head-publication-clock))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-head-held-winner-closes-further-offers-through-publication
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (shell (fq468-g50-head-publication-view))
          (end (+ k (* 2 n))))
     (implies (and (natp n) (natp k) (natp slot) (< slot 2049) (natp winner) (< winner 4019)
                   (fq468-g50-head-publication-input-samples n k envs outs)
                   (fq468-head-accepted-winner-is-closed shell k outs)
                   (fq468-head-publication-ranked winner slot shell k outs))
              (and (fq468-g50-head-publication-input-history n k offer envs outs)
                   (fq468-head-accepted-winner-is-closed shell end outs)
                   (fq468-head-publication-ranked winner slot shell end outs))))
   :hints (("Goal" :induct (fq468-g50-head-publication-input-samples
                            n k envs (fsm-eval envs initst (g50-candidate-board-fsm)))
            :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-g50-head-publication-input-sample
                                fq468-head-publication-ranked fq468-g50-head-publication-needs-winner))
           ("Subgoal *1/2" :use fq468-head-sample-with-owned-winner-needs-no-further-offer))
   :rule-classes nil))

(local
 (defthm fq468-head-sampled-first-offer-retains-the-winner-and-closes-its-admission
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (shell (fq468-g50-head-publication-view))
          (raw (fq468-head-shell-clock-fsm-output-map)))
     (implies (and (natp k) (natp slot) (< slot 2049) (natp winner) (< winner 4019)
                   (fq468-g50-head-publication-input-sample k envs outs)
                   (fq468-head-awaits-first-winner shell k outs)
                   (fq468-head-publication-ranked winner slot shell k outs)
                   (equal (fq468-projection-tile-pin 'wv-seen raw k outs) 1)
                   (equal (fq468-projection-tile-pin 'of-seen raw k outs) winner))
              (and (equal (fq468-projection-tile-pin 'winner-transfer shell k outs) 1)
                   (fq468-head-accepted-winner-is-closed shell (+ 2 k) outs)
                   (fq468-head-publication-ranked winner slot shell (+ 2 k) outs))))
   :hints (("Goal"
            :use (fq468-g50-head-terminal-winner-transfer-is-the-eligible-offer
                  fq468-head-native-offer-sample-inherits-the-next-rank
                  (:instance fq468-head-terminal-rank-fits-the-tape-count-register
                             (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                  (:instance fq468-head-ordered-clock-preserves-winner-admission-state
                             (shell (fq468-g50-head-publication-view))
                             (outs (fsm-eval envs initst (g50-candidate-board-fsm)))))
            :in-theory (e/d (fq468-head-awaits-first-winner fq468-g50-head-publication-needs-winner
                             fq468-g50-head-publication-sample fq468-g50-head-publication-view
                             fq468-projection-tile-pin)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx
                             fq468-g50-head-publication-input-sample fq468-head-publication-ranked
                             fq468-head-publication-clock))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-head-split-publication-input-samples
   (implies (and (natp before) (natp after) (natp k)
                 (fq468-g50-head-publication-input-samples (+ before 1 after) k envs outs))
            (let ((offer (+ k (* 2 before))))
              (and (fq468-g50-head-publication-input-samples before k envs outs)
                   (fq468-g50-head-publication-input-sample offer envs outs)
                   (fq468-g50-head-publication-input-samples after (+ 2 offer) envs outs))))
   :hints (("Goal" :induct (fq468-g50-head-publication-input-samples before k envs outs)
            :in-theory (disable fq468-g50-head-publication-input-sample)
            :expand ((:free (m) (fq468-g50-head-publication-input-samples m k envs outs)))))
   :rule-classes nil))

(local
 (defthm fq468-head-join-publication-history-at-its-winner-offer
   (let ((offer (+ k (* 2 before))))
     (implies (and (natp k) (natp before) (natp after)
                   (fq468-g50-head-publication-input-history before k offer envs outs)
                   (fq468-g50-head-publication-input-sample offer envs outs)
                   (fq468-g50-head-publication-input-history after (+ 2 offer) offer envs outs))
              (fq468-g50-head-publication-input-history (+ before 1 after) k offer envs outs)))
   :hints (("Goal" :induct (fq468-g50-head-publication-input-history before k offer envs outs)
            :in-theory (disable fq468-g50-head-publication-input-sample fq468-g50-head-publication-needs-winner)
            :expand ((:free (m at) (fq468-g50-head-publication-input-history m k at envs outs)))))
   :rule-classes nil))

(local
 (defthm fq468-head-selector-offer-and-shell-use-the-same-token-and-valid
   (let ((raw (fq468-head-shell-clock-fsm-output-map))
         (offer (fq468-g50-head-shell-winner-view)))
     (and (equal (fq468-projection-tile-pin 'wv-seen raw k outs)
                 (fq468-projection-tile-pin 'winner-valid offer k outs))
          (equal (fq468-projection-tile-pin 'of-seen raw k outs)
                 (fq468-projection-tile-pin 'winner-id offer k outs))))
   :hints (("Goal" :in-theory (e/d (fq468-g50-head-shell-winner-view fq468-projection-tile-pin)
                                 (lhs-eval-zx))))
   :rule-classes nil))

(local
 (defthm fq468-head-model-scan-supplies-the-selector-clock-window
   (implies (fq468-head-model-selector-scan n k xs input-exp image argmax outs)
            (and (natp k) (natp n) (fq468-head-selector-window n k argmax outs)))
   :hints (("Goal" :in-theory (enable fq468-head-model-selector-scan)))
   :rule-classes nil))

(local
 (defthm fq468-head-publication-opens-awaiting-its-first-winner
   (implies (and (equal (fq468-projection-tile-pin 'phase shell k outs) 21)
                 (equal (fq468-projection-tile-pin 'tape-count shell k outs) slot)
                 (equal (fq468-projection-tile-pin 'winner-seen shell k outs) 0))
            (and (fq468-head-awaits-first-winner shell k outs)
                 (fq468-head-publication-ranked winner slot shell k outs)))
   :hints (("Goal" :in-theory (enable fq468-head-awaits-first-winner fq468-head-publication-ranked)))
   :rule-classes nil))

(defthm fq468-g50-head-selector-and-shell-determine-the-only-winner-offer
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (argmax (fq468-g50-head-argmax-clock-view))
         (shell (fq468-g50-head-publication-view))
         (k (+ selector-start (* 2 lead)))
         (selector-clocks (+ lead before))
         (offer (+ selector-start (* 2 selector-clocks)))
         (n (+ before 1 after)))
    (implies (and (natp lead) (natp before) (natp after) (natp slot) (< slot 2049)
                  (fq468-head-model-selector-scan selector-clocks selector-start xs input-exp image argmax outs)
                  (not (equal (fq468-projection-tile-pin 'phase argmax offer outs) 4))
                  (fq468-g50-head-selector-environment offer envs outs)
                  (fq468-g50-head-selector-live-sample offer outs)
                  (fq468-g50-head-winner-registers-known offer outs)
                  (equal (fq468-projection-tile-pin 'phase shell k outs) 21)
                  (equal (fq468-projection-tile-pin 'tape-count shell k outs) slot)
                  (equal (fq468-projection-tile-pin 'winner-seen shell k outs) 0)
                  (fq468-g50-head-publication-input-samples n k envs outs))
             (and (fq468-g50-head-publication-input-history n k offer envs outs)
                  (equal (fq468-projection-tile-pin 'winner-transfer shell offer outs) 1))))
  :hints (("Goal"
           :use ((:instance fq468-g50-head-shell-sees-the-retired-model-token
                            (k selector-start) (n (+ lead before)))
                 (:instance fq468-head-model-scan-supplies-the-selector-clock-window
                            (k selector-start) (n (+ lead before))
                            (argmax (fq468-g50-head-argmax-clock-view))
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-head-publication-opens-awaiting-its-first-winner
                            (k (+ selector-start (* 2 lead)))
                            (shell (fq468-g50-head-publication-view))
                            (winner (hc-tuple-id (fq468-head-model-winner xs input-exp image)))
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-head-selector-offer-and-shell-use-the-same-token-and-valid
                            (k (+ selector-start (* 2 (+ lead before))))
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-head-selector-window-suffix
                            (k selector-start) (skip lead) (n before)
                            (argmax (fq468-g50-head-argmax-clock-view))
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-head-split-publication-input-samples
                            (k (+ selector-start (* 2 lead)))
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-head-selector-prefix-preserves-the-shell-wait-for-its-first-winner
                            (k (+ selector-start (* 2 lead))) (n before)
                            (offer (+ selector-start (* 2 (+ lead before))))
                            (winner (hc-tuple-id (fq468-head-model-winner xs input-exp image))))
                 (:instance fq468-head-sampled-first-offer-retains-the-winner-and-closes-its-admission
                            (k (+ selector-start (* 2 (+ lead before))))
                            (winner (hc-tuple-id (fq468-head-model-winner xs input-exp image))))
                 (:instance fq468-head-held-winner-closes-further-offers-through-publication
                            (k (+ 2 selector-start (* 2 (+ lead before)))) (n after)
                            (offer (+ selector-start (* 2 (+ lead before))))
                            (winner (hc-tuple-id (fq468-head-model-winner xs input-exp image))))
                 (:instance fq468-head-join-publication-history-at-its-winner-offer
                            (k (+ selector-start (* 2 lead)))
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm)))))
           :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-head-model-winner
                               fq468-head-model-selector-scan fq468-head-publication-ranked
                               fq468-head-selector-window fq468-g50-head-publication-input-samples
                               fq468-g50-head-publication-input-history fq468-g50-head-publication-input-sample)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-head-serializes-the-model-winner-from-the-scan-and-publication-clocks
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (argmax (fq468-g50-head-argmax-clock-view))
         (shell (fq468-g50-head-publication-view))
         (uart (fq468-g50-head-uart-result-view))
         (reply (fq468-g50-head-uart-reply-view))
         (k (+ selector-start (* 2 lead)))
         (selector-clocks (+ lead before))
         (offer (+ selector-start (* 2 selector-clocks)))
         (n (+ before 1 after))
         (end (+ k (* 2 n)))
         (send (+ 2 end))
         (winner (hc-tuple-id (fq468-head-model-winner xs input-exp image))))
    (implies (and (natp lead) (natp before) (natp after) (natp reply-clocks) (natp slot) (< slot 2049)
                  (fq468-head-model-selector-scan selector-clocks selector-start xs input-exp image argmax outs)
                  (not (equal (fq468-projection-tile-pin 'phase argmax offer outs) 4))
                  (fq468-g50-head-selector-environment offer envs outs)
                  (fq468-g50-head-selector-live-sample offer outs)
                  (fq468-g50-head-winner-registers-known offer outs)
                  (equal (fq468-projection-tile-pin 'phase shell k outs) 21)
                  (equal (fq468-projection-tile-pin 'tape-count shell k outs) slot)
                  (equal (fq468-projection-tile-pin 'winner-seen shell k outs) 0)
                  (fq468-g50-head-publication-input-samples n k envs outs)
                  (fq468-g50-head-publication-input-sample end envs outs)
                  (equal (fq468-projection-tile-pin 'phase shell end outs) 22)
                  (fq468-g50-head-uart-route-sample end envs outs)
                  (fq468-g50-head-uart-core-clock end envs outs)
                  (equal (fq468-projection-tile-pin 'phase uart end outs) 2)
                  (equal (fq468-projection-tile-pin 'clear-pending uart end outs) 0)
                  (fq468-g50-head-uart-reply-samples reply-clocks send envs outs)
                  (fq468-g50-head-uart-pad-launch-samples reply-clocks send envs outs)
                  (equal (fq468-projection-tile-pin 'phase reply (+ send (* 2 reply-clocks)) outs) 4))
             (and (equal (fq468-projection-tile-pin 'winner-transfer shell offer outs) 1)
                  (equal (fq468-head-count-publication n k 'generated-commit shell outs) 1)
                  (equal (fq468-head-count-publication n k 'token-transfer shell outs) 0)
                  (equal (fq468-projection-tile-pin 'token-transfer shell end outs) 1)
                  (equal (fq468-head-tape-word slot shell send outs) winner)
                  (equal (fq468-uart-reply-pad-characters reply-clocks send reply
                                                       (fq468-g50-head-uart-transmitter-view) outs)
                         (fq468-uart-framed-reply (fq468-uart-step-frame winner))))))
  :hints (("Goal"
           :use (fq468-g50-head-selector-and-shell-determine-the-only-winner-offer
                 (:instance fq468-head-model-scan-supplies-the-selector-clock-window
                            (k selector-start) (n (+ lead before))
                            (argmax (fq468-g50-head-argmax-clock-view))
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-g50-head-publishes-the-retired-model-maximum-to-tape-and-uart
                            (k (+ selector-start (* 2 lead))) (n (+ before 1 after))
                            (selector-clocks (+ lead before))))
           :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-head-model-winner
                               fq468-head-model-selector-scan fq468-head-selector-window
                               fq468-g50-head-publication-input-samples fq468-g50-head-publication-input-history
                               fq468-head-count-publication fq468-uart-reply-pad-characters
                               fq468-uart-framed-reply fq468-uart-step-frame fq468-head-tape-word)
           :do-not-induct t))
  :rule-classes nil)
