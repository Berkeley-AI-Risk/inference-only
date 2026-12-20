(in-package "SV")

(include-book "head-publication-native-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-uart-native-frame" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-uart-response-theorem
  fq468-g50-uart-result-wait-offers-ready fq468-uart-result-wait-ready-algebra
  :bindings ((phase 2))
  :outputs (result-ready)
  :concl (equal result-ready 1)))

(local
 (defthm fq468-head-publication-and-uart-use-the-same-shell-pins
   (let ((shell (fq468-g50-head-publication-view))
         (raw (fq468-head-shell-clock-fsm-output-map)))
     (and (equal (fq468-projection-tile-pin 'token shell k outs)
                 (fq468-projection-tile-pin 'token raw k outs))
          (equal (fq468-projection-tile-pin 'token-ready shell k outs)
                 (fq468-projection-tile-pin 'ready-seen raw k outs))
          (equal (fq468-projection-tile-pin 'token-transfer shell k outs)
                 (fq468-projection-tile-pin 'release raw k outs))))
   :hints (("Goal" :in-theory (e/d (fq468-g50-head-publication-view fq468-projection-tile-pin)
                                 (lhs-eval-zx))))
   :rule-classes nil))

(defthm fq468-g50-head-uart-wait-supplies-ready-to-the-live-shell
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (uart (fq468-g50-head-uart-result-view))
         (shell (fq468-g50-head-publication-view)))
    (implies (and (fq468-g50-head-uart-route-sample k envs outs)
                  (fq468-g50-head-uart-core-clock k envs outs)
                  (equal (fq468-projection-tile-pin 'phase uart k outs) 2))
             (equal (fq468-projection-tile-pin 'token-ready shell k outs) 1)))
  :hints (("Goal"
           :use ((:instance fq468-g50-uart-result-wait-offers-ready (base-cycle k))
                 (:instance fq468-g50-uart-live-result-transfer-is-the-same-shell-transfer (base-cycle k)))
           :in-theory (e/d (fq468-g50-head-uart-route-sample fq468-g50-head-uart-core-clock
                            fq468-g50-head-uart-result-view fq468-g50-head-publication-view
                            fq468-projection-tile-pin)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            fq468-uart-guarded-result-ports-fsm-constraints
                            fq468-uart-response-edge-fsm-constraints unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-head-commits-once-and-serializes-the-same-step-token
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (shell (fq468-g50-head-publication-view))
         (uart (fq468-g50-head-uart-result-view))
         (reply (fq468-g50-head-uart-reply-view))
         (end (+ k (* 2 n)))
         (send (+ 2 end)))
    (implies (and (natp n) (natp k) (natp reply-clocks)
                  (natp winner) (< winner 4019) (natp slot) (< slot 2049)
                  (equal (fq468-projection-tile-pin 'phase shell k outs) 21)
                  (fq468-head-publication-ranked winner slot shell k outs)
                  (fq468-g50-head-publication-samples n k winner envs outs)
                  (fq468-g50-head-publication-sample winner end envs outs)
                  (equal (fq468-projection-tile-pin 'phase shell end outs) 22)
                  (fq468-g50-head-uart-route-sample end envs outs)
                  (fq468-g50-head-uart-core-clock end envs outs)
                  (equal (fq468-projection-tile-pin 'phase uart end outs) 2)
                  (equal (fq468-projection-tile-pin 'clear-pending uart end outs) 0)
                  (fq468-g50-head-uart-reply-samples reply-clocks send envs outs)
                  (fq468-g50-head-uart-pad-launch-samples reply-clocks send envs outs)
                  (equal (fq468-projection-tile-pin 'phase reply (+ send (* 2 reply-clocks)) outs) 4))
             (and (equal (fq468-head-count-publication n k 'generated-commit shell outs) 1)
                  (equal (fq468-head-count-publication n k 'token-transfer shell outs) 0)
                  (equal (fq468-projection-tile-pin 'token-transfer shell end outs) 1)
                  (equal (fq468-head-tape-word slot shell send outs) winner)
                  (equal (fq468-uart-reply-pad-characters reply-clocks send reply
                                                       (fq468-g50-head-uart-transmitter-view) outs)
                         (fq468-uart-framed-reply (fq468-uart-step-frame winner))))))
  :hints (("Goal"
           :use (fq468-g50-head-publication-retires-the-sole-committed-token
                 (:instance fq468-head-publication-and-uart-use-the-same-shell-pins
                            (k (+ k (* 2 n))) (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-g50-head-uart-wait-supplies-ready-to-the-live-shell (k (+ k (* 2 n))))
                 (:instance fq468-g50-head-uart-pad-serializes-the-step-reply-of-the-accepted-shell-token
                            (k (+ k (* 2 n))) (n reply-clocks)))
           :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-head-count-publication
                               fq468-g50-head-publication-sample fq468-head-publication-ranked
                               fq468-g50-head-publication-samples fq468-uart-reply-pad-characters
                               fq468-uart-framed-reply fq468-uart-step-frame fq468-head-tape-word)
           :do-not-induct t))
  :rule-classes nil)

; Pin history identifies the one offer eligible for acceptance. Its data
; comes from the certified selector on that clock.
(defun fq468-g50-head-publication-input-history (n k winner-clock envs outs)
  (if (zp n)
      t
    (and (fq468-g50-head-publication-input-sample k envs outs)
         (implies (fq468-g50-head-publication-needs-winner k outs)
                  (equal k winner-clock))
         (fq468-g50-head-publication-input-history (1- n) (+ 2 k) winner-clock envs outs))))

(local
 (defthm fq468-head-publication-binds-the-single-offer-clock
   (implies (and (fq468-g50-head-publication-input-history n k winner-clock envs outs)
                 (equal (fq468-projection-tile-pin 'of-seen (fq468-head-shell-clock-fsm-output-map)
                                                    winner-clock outs)
                        winner))
            (fq468-g50-head-publication-samples n k winner envs outs))
   :hints (("Goal"
            :induct (fq468-g50-head-publication-input-history n k winner-clock envs outs)
            :in-theory (enable fq468-g50-head-publication-sample)))
   :rule-classes nil))

(local
 (defthm fq468-head-publication-hold-does-not-need-a-winner-offer
   (implies (and (fq468-g50-head-publication-input-sample k envs outs)
                 (equal (fq468-projection-tile-pin 'phase (fq468-g50-head-publication-view) k outs) 22))
            (fq468-g50-head-publication-sample winner k envs outs))
   :hints (("Goal"
            :in-theory (e/d (fq468-g50-head-publication-sample fq468-g50-head-publication-needs-winner
                             fq468-g50-head-publication-view fq468-projection-tile-pin)
                            (lhs-eval-zx))))
   :rule-classes nil))

(local
 (defthm fq468-head-publication-offer-is-the-selector-winner-wire
   (equal (fq468-projection-tile-pin 'of-seen (fq468-head-shell-clock-fsm-output-map) k outs)
          (fq468-projection-tile-pin 'winner-id (fq468-g50-head-shell-winner-view) k outs))
   :hints (("Goal" :in-theory (e/d (fq468-g50-head-shell-winner-view fq468-projection-tile-pin)
                                 (lhs-eval-zx))))
   :rule-classes nil))

(defthm fq468-g50-head-publishes-the-retired-model-maximum-to-tape-and-uart
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (argmax (fq468-g50-head-argmax-clock-view))
         (shell (fq468-g50-head-publication-view))
         (uart (fq468-g50-head-uart-result-view))
         (reply (fq468-g50-head-uart-reply-view))
         (offer (+ selector-start (* 2 selector-clocks)))
         (winner (hc-tuple-id (fq468-head-model-winner xs input-exp image)))
         (end (+ k (* 2 n)))
         (send (+ 2 end)))
    (implies (and (natp n) (natp k) (natp reply-clocks) (natp slot) (< slot 2049)
                  (fq468-head-model-selector-scan selector-clocks selector-start xs input-exp image argmax outs)
                  (not (equal (fq468-projection-tile-pin 'phase argmax offer outs) 4))
                  (fq468-g50-head-selector-environment offer envs outs)
                  (fq468-g50-head-selector-live-sample offer outs)
                  (fq468-g50-head-winner-registers-known offer outs)
                  (equal (fq468-projection-tile-pin 'phase shell k outs) 21)
                  (equal (fq468-projection-tile-pin 'tape-count shell k outs) slot)
                  (equal (fq468-projection-tile-pin 'winner-seen shell k outs) 0)
                  (fq468-g50-head-publication-input-history n k offer envs outs)
                  (fq468-g50-head-publication-input-sample end envs outs)
                  (equal (fq468-projection-tile-pin 'phase shell end outs) 22)
                  (fq468-g50-head-uart-route-sample end envs outs)
                  (fq468-g50-head-uart-core-clock end envs outs)
                  (equal (fq468-projection-tile-pin 'phase uart end outs) 2)
                  (equal (fq468-projection-tile-pin 'clear-pending uart end outs) 0)
                  (fq468-g50-head-uart-reply-samples reply-clocks send envs outs)
                  (fq468-g50-head-uart-pad-launch-samples reply-clocks send envs outs)
                  (equal (fq468-projection-tile-pin 'phase reply (+ send (* 2 reply-clocks)) outs) 4))
             (and (equal (fq468-head-count-publication n k 'generated-commit shell outs) 1)
                  (equal (fq468-head-count-publication n k 'token-transfer shell outs) 0)
                  (equal (fq468-projection-tile-pin 'token-transfer shell end outs) 1)
                  (equal (fq468-head-tape-word slot shell send outs) winner)
                  (equal (fq468-uart-reply-pad-characters reply-clocks send reply
                                                       (fq468-g50-head-uart-transmitter-view) outs)
                         (fq468-uart-framed-reply (fq468-uart-step-frame winner))))))
  :hints (("Goal"
           :use ((:instance fq468-g50-head-shell-sees-the-retired-model-token
                            (k selector-start) (n selector-clocks))
                 (:instance fq468-head-publication-offer-is-the-selector-winner-wire
                            (k (+ selector-start (* 2 selector-clocks)))
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-head-publication-binds-the-single-offer-clock
                            (winner-clock (+ selector-start (* 2 selector-clocks)))
                            (winner (hc-tuple-id (fq468-head-model-winner xs input-exp image)))
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-head-publication-hold-does-not-need-a-winner-offer
                            (k (+ k (* 2 n)))
                            (winner (hc-tuple-id (fq468-head-model-winner xs input-exp image)))
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-g50-head-commits-once-and-serializes-the-same-step-token
                            (winner (hc-tuple-id (fq468-head-model-winner xs input-exp image)))))
           :in-theory (e/d (fq468-head-publication-ranked)
                           (fsm-eval g50-candidate-board-fsm fq468-head-count-publication
                            fq468-g50-head-publication-sample fq468-g50-head-publication-input-history
                            fq468-g50-head-publication-samples fq468-uart-reply-pad-characters
                            fq468-uart-framed-reply fq468-uart-step-frame fq468-head-tape-word
                            fq468-head-model-winner fq468-head-model-selector-scan))
           :do-not-induct t))
  :rule-classes nil)
