(in-package "SV")

(include-book "uart-machine-service-from-shell-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq565-uart-shell-modeled-step-transfer (shell snapshot)
  (fq565-uart-pin-and-step-transfer (first snapshot) (list (first shell) (fourth shell))))

(defun fq565-uart-shell-model-excludes-step (samples shell snapshot)
  (if (endp samples)
      t
    (and (equal (fq565-uart-shell-modeled-step-transfer (car shell) snapshot) 0)
         (fq565-uart-shell-model-excludes-step
          (cdr samples) (cdr shell)
          (fq565-uart-with-shell-step (car samples) (car shell) snapshot)))))

(local
 (defthm fq565-uart-shell-service-decodes-the-physical-step-take
   (b* ((outs (fq468-outputs envs initst))
        (shell (fq565-uart-shell-service-at k outs))
        (snapshot (fq565-uart-with-serializer-at k outs)))
     (implies (and (natp k) (fq565-uart-with-shell-clock k envs outs)
                   (fq565-uart-with-serializer-defined-p snapshot))
              (equal (fq468-shell-prefix-pin 'step-take k outs)
                     (fq565-uart-shell-modeled-step-transfer shell snapshot))))
   :hints (("Goal"
            :use ((:instance fq565-g50-uart-step-decode-and-shell-ready-determine-the-physical-step-transfer
                    (base-cycle k)))
            :in-theory (e/d (fq565-uart-with-shell-clock fq565-uart-shell-service-at
                             fq565-uart-shell-service-pin fq565-uart-shell-service-defined-p
                             fq565-uart-shell-modeled-step-transfer fq565-uart-pin-and-step-transfer
                             fq565-uart-with-serializer-at fq565-uart-with-serializer-defined-p
                             fq565-uart-pin-and-control-at fq565-uart-pin-and-control-defined-p
                             fq565-uart-receiver-and-request-at fq565-uart-bridge-control-defined-p
                             fq565-uart-bridge-control-at fq565-uart-bridge-control-pin
                             fq468-shell-prefix-pin fq468-clock fq468-outputs fq468-projection-tile-pin
                             (:e fq565-uart-bridge-control-ports-fsm-output-map)
                             (:e fq565-uart-shell-service-ports-fsm-output-map)
                             (:e fq565-uart-step-transfer-ports-fsm-constraints)
                             (:e fq565-uart-shell-service-ports-fsm-constraints)
                             (:e fq468-shell-prefix-admission-ports-fsm-output-map))
                            ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                             nth nthcdr take unsigned-byte-p fq565-uart-modeled-shell-step-transfer
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                             (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq565-g50-the-uart-shell-model-determines-step-free-windows
  (b* ((outs (fq468-outputs envs initst))
       (snapshot (fq565-uart-with-serializer-at k outs)))
    (implies (and (natp n) (natp k) (fq565-uart-with-shell-window n k envs outs)
                  (fq565-uart-with-serializer-defined-p snapshot))
             (equal (fq565-shell-no-step-transfer-prefix n k outs)
                    (fq565-uart-shell-model-excludes-step (fq468-uart-rx-input-window n k envs)
                                                         (fq565-uart-shell-service-window n k outs)
                                                         snapshot))))
  :hints (("Goal"
           :induct (fq565-uart-with-shell-window n k envs (fq468-outputs envs initst))
           :in-theory (disable (tau-system) fq468-outputs fq565-uart-with-serializer-at
                               fq565-uart-with-serializer-defined-p fq565-uart-with-shell-clock
                               fq565-uart-with-shell-step fq565-uart-shell-modeled-step-transfer
                               fq565-uart-shell-service-at fq468-uart-rx-pad-input fq468-shell-prefix-pin)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (fq565-g50-joint-uart-control-uses-the-native-guarded-shell-service-on-each-clock
                 fq565-uart-shell-service-decodes-the-physical-step-take)
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq565-uart-shell-window-start-after-reset-is-natural
   (implies (and (natp reset) (natp before))
            (natp (+ (+ 2 reset) (* 2 before))))
   :rule-classes nil))

(defthm fq565-g50-reset-rx-and-the-native-shell-determine-the-uart-step-free-windows
  (b* ((outs (fq468-outputs envs initst))
       (start (+ 2 reset))
       (k (+ start (* 2 before)))
       (snapshot (fq565-uart-run-with-shell (fq468-uart-rx-input-window before start envs)
                                           (fq565-uart-shell-service-window before start outs)
                                           *fq565-uart-initial-with-serializer*)))
    (implies (and (natp reset) (natp before) (natp n)
                  (fq565-uart-with-serializer-reset-clock reset envs outs)
                  (fq565-uart-with-shell-window before start envs outs)
                  (fq565-uart-with-shell-window n k envs outs))
             (equal (fq565-shell-no-step-transfer-prefix n k outs)
                    (fq565-uart-shell-model-excludes-step
                     (fq468-uart-rx-input-window n k envs)
                     (fq565-uart-shell-service-window n k outs) snapshot))))
  :hints (("Goal"
           :use (fq565-uart-shell-window-start-after-reset-is-natural
                 (:instance fq565-g50-uart-control-and-handshakes-follow-from-reset-rx-and-native-shell-history
                   (n before))
                 (:instance fq565-g50-the-uart-shell-model-determines-step-free-windows
                   (k (+ (+ 2 reset) (* 2 before)))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
