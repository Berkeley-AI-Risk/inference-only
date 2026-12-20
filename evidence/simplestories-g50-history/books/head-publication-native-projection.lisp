(in-package "SV")

(include-book "head-publication-native-offer-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-publication-native-last-row" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthm fq468-g50-head-publishes-the-winner-of-the-completed-physical-projection
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (argmax (fq468-g50-head-argmax-clock-view))
         (raw (fq468-head-shell-clock-fsm-output-map))
         (shell (fq468-g50-head-publication-view))
         (uart (fq468-g50-head-uart-result-view))
         (reply (fq468-g50-head-uart-reply-view))
         (ordinal (fq468-head-last-admission-ordinal selector-clocks selector-start argmax outs))
         (last (+ selector-start (* 2 (nfix ordinal))))
         (lead (+ 1 (nfix ordinal)))
         (k (+ selector-start (* 2 lead)))
         (before (- selector-clocks lead))
         (offer (+ selector-start (* 2 selector-clocks)))
         (n (+ before 1 after))
         (end (+ k (* 2 n)))
         (send (+ 2 end))
         (winner (hc-tuple-id (fq468-head-model-winner xs input-exp image))))
    (implies (and (natp selector-start) (natp selector-clocks) (natp after)
                  (natp reply-clocks) (natp slot) (< slot 2049)
                  (equal (fq468-projection-tile-pin 'phase argmax selector-start outs) 1)
                  (equal (fq468-projection-tile-pin 'expected-row argmax selector-start outs) 0)
                  (not (fq468-head-best-row argmax selector-start outs))
                  (fq468-g50-head-selector-samples selector-clocks selector-start envs outs)
                  (fq468-g50-head-result-cut-samples cuts 0 selector-start engine envs outs)
                  (fq468-head-completed-group-cuts cuts 0 selector-start xs input-exp image engine tiles
                                                   (fq468-g50-head-wrapper-view) outs)
                  (fq468-head-transcript-spans-share-transfers selector-clocks (fq468-head-cut-clocks cuts)
                                                              selector-start argmax outs)
                  (signed-byte-p 8 input-exp) (<= -101 input-exp)
                  (fq468-head-image-has-pinned-tied-regions image)
                  (fq468-g50-head-shell-live-clock last envs outs)
                  (equal (fq468-projection-tile-pin 'tape-count shell last outs) slot)
                  (equal (fq468-projection-tile-pin 'winner-seen shell last outs) 0)
                  (unsigned-byte-p 1 (fq468-projection-tile-pin 'ds-seen raw last outs))
                  (unsigned-byte-p 1 (fq468-projection-tile-pin 'dv-seen raw last outs))
                  (unsigned-byte-p 12 (fq468-projection-tile-pin 'held-seen raw last outs))
                  (unsigned-byte-p 12 (fq468-projection-tile-pin 'gt-seen raw last outs))
                  (not (equal (fq468-projection-tile-pin 'phase argmax offer outs) 4))
                  (fq468-g50-head-selector-environment offer envs outs)
                  (fq468-g50-head-selector-live-sample offer outs)
                  (fq468-g50-head-winner-registers-known offer outs)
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
           :use ((:instance fq468-g50-head-completed-projection-establishes-the-model-selector-scan
                            (n selector-clocks) (k selector-start))
                 (:instance fq468-g50-head-completed-transcript-determines-the-final-accepted-row-clock
                            (n selector-clocks) (k selector-start))
                 (:instance fq468-g50-head-live-final-selector-admission-is-the-shell-last-transfer
                            (k (+ selector-start (* 2 (nfix
                              (fq468-head-last-admission-ordinal selector-clocks selector-start
                                (fq468-g50-head-argmax-clock-view)
                                (fsm-eval envs initst (g50-candidate-board-fsm))))))))
                 (:instance fq468-g50-head-last-row-establishes-the-publication-entry
                            (k (+ selector-start (* 2 (nfix
                              (fq468-head-last-admission-ordinal selector-clocks selector-start
                                (fq468-g50-head-argmax-clock-view)
                                (fsm-eval envs initst (g50-candidate-board-fsm)))))))
                            (winner (hc-tuple-id (fq468-head-model-winner xs input-exp image))))
                 (:instance fq468-g50-head-serializes-the-model-winner-from-the-scan-and-publication-clocks
                            (lead (+ 1 (nfix (fq468-head-last-admission-ordinal selector-clocks selector-start
                                               (fq468-g50-head-argmax-clock-view)
                                               (fsm-eval envs initst (g50-candidate-board-fsm))))))
                            (before (- selector-clocks (+ 1 (nfix
                              (fq468-head-last-admission-ordinal selector-clocks selector-start
                                (fq468-g50-head-argmax-clock-view)
                                (fsm-eval envs initst (g50-candidate-board-fsm)))))))))
           :in-theory (e/d (fq468-head-publication-ranked)
                           (fsm-eval g50-candidate-board-fsm fq468-head-model-winner
                            fq468-head-model-selector-scan fq468-head-cut-clocks
                            fq468-head-last-admission-ordinal
                            fq468-g50-head-selector-samples fq468-g50-head-result-cut-samples
                            fq468-head-completed-group-cuts fq468-g50-head-publication-input-samples
                            fq468-head-count-publication fq468-uart-reply-pad-characters
                            fq468-uart-framed-reply fq468-uart-step-frame fq468-head-tape-word
                            signed-byte-p unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)
