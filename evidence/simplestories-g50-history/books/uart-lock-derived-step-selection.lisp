(in-package "SV")

(include-book "uart-lock-derived-step-transfer-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (defattach fgl::fgl-satlink-config hc-checked-solver))
(value-triple (acl2::tshell-ensure))

(defund fq565-uart-native-step-selection (phase command active step-ready)
  (list (if (and (equal phase 1) (equal command 1) (equal active 1)) 1 0)
        (fq565-uart-modeled-shell-step-transfer phase command active step-ready)))

(defsvtv$ fq565-uart-step-selection-ports :design *g50-board-design*
  :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
  :stages
  ((:label sample
    :overrides (("u_fixed_uart.state_q" phase :cond phase-c :output phase-seen)
                ("u_fixed_uart.command_q" command :cond command-c :output command-seen)
                ("u_fixed_uart.clear_pending_q" pending :cond pending-c :output pending-seen)
                ("u_machine.u_machine.machine_active" active :cond active-c :output active-seen)
                ("u_machine.u_machine.u_token_shell.step_ready_o"
                 step-ready :cond step-ready-c :output step-ready-seen))
    :outputs (("u_machine.u_machine.u_token_shell.step_valid_i" step-valid)
              ("u_machine.u_machine.u_token_shell.step_transfer" step-take)))))

(def-svtv-data-export fq565-uart-step-selection-data)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-refinement fq565-uart-step-selection-ports fq565-uart-step-selection-data
     :svtv-spec fq565-uart-step-selection-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq565-uart-step-selection-algebra
     :svtv fq565-uart-step-selection-ports :svtv-spec fq565-uart-step-selection-spec
     :input-vars () :spec-override-vars () :override-vars (phase command pending active step-ready)
     :unsigned-byte-hyps t :output-vars (step-valid step-take)
     :enable (fq565-uart-native-step-selection fq565-uart-modeled-shell-step-transfer)
     :concl (equal (list step-valid step-take)
                   (fq565-uart-native-step-selection phase command active step-ready))))
 (make-event
  '(def-svtv-to-fsm-thm fq565-g50-uart-control-and-native-shell-ready-determine-step-offer-and-acceptance
     :svtv-spec-thmname fq565-uart-step-selection-algebra
     :eliminate-override-vars :all :rule-classes nil)))

(defund fq565-uart-native-step-at (k outs)
  (list (fq468-shell-prefix-pin 'step-seen k outs)
        (fq468-shell-prefix-pin 'step-take k outs)))

(defund fq565-uart-modeled-step-from-lock-state (uart lock ready)
  (b* ((control (third (first uart))))
    (fq565-uart-native-step-selection (first control) (second control) (logtail 1 (third lock)) ready)))

(local
 (defthm fq565-uart-defined-lock-and-bridge-determine-the-native-step
   (b* ((outs (fq468-outputs envs initst))
        (uart (fq565-uart-with-serializer-at k outs))
        (lock (fq565-board-lock-release-at k outs)))
     (implies (and (natp k) (fq565-uart-shell-with-lock-clock k envs outs)
                   (fq565-uart-with-serializer-defined-p uart)
                   (fq565-board-lock-release-defined-p lock))
              (equal (fq565-uart-native-step-at k outs)
                     (fq565-uart-modeled-step-from-lock-state
                      uart lock (third (fq565-uart-shell-service-without-active-at k outs))))))
   :hints (("Goal"
            :use ((:instance fq565-g50-uart-control-and-native-shell-ready-determine-step-offer-and-acceptance
                    (base-cycle k))
                  (:instance fq565-g50-model-lock-synchronization-and-activation-follow-the-sampled-lock-and-terminal
                    (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                  (:instance bitops::unsigned-byte-p-of-logtail (acl2::size1 1) (acl2::size 1)
                    (acl2::i (third (fq565-board-lock-release-at k (fq468-outputs envs initst))))))
            :in-theory (e/d (fq565-uart-shell-with-lock-clock fq565-uart-with-serializer-at
                             fq565-uart-with-serializer-defined-p fq565-uart-pin-and-control-at
                             fq565-uart-pin-and-control-defined-p fq565-uart-receiver-and-request-at
                             fq565-uart-bridge-control-at fq565-uart-bridge-control-defined-p
                             fq565-uart-bridge-control-pin fq565-uart-native-step-at fq468-shell-prefix-pin
                             fq565-uart-modeled-step-from-lock-state fq565-uart-shell-service-without-active-at
                             fq565-uart-shell-service-pin fq565-board-lock-release-clock
                             fq565-board-lock-release-at fq565-board-lock-release-defined-p
                             fq565-board-lock-release-pin fq565-board-lock-pad
                             fq468-clock fq468-outputs fq468-projection-tile-pin
                             (:e fq565-uart-step-selection-ports-fsm-constraints)
                             (:e fq565-uart-shell-service-ports-fsm-constraints)
                             (:e fq565-uart-shell-service-ports-fsm-output-map)
                             (:e fq565-uart-bridge-control-ports-fsm-output-map)
                             (:e fq565-board-lock-release-ports-fsm-output-map)
                             (:e fq468-shell-prefix-admission-ports-fsm-output-map))
                            ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                             nth nthcdr take unsigned-byte-p logtail fq565-uart-native-step-selection
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                             (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
            :do-not-induct t))
   :rule-classes nil))

(defund fq565-uart-lock-rooted-step-selection (reset n envs outs)
  (b* ((start (+ 2 reset))
       (k (+ start (* 2 n)))
       (history (fq565-board-lock-history n start envs outs))
       (shell (fq565-uart-shell-service-with-modeled-activation
               history (fq565-uart-shell-service-without-active-window n start outs) '(0 0 0)))
       (uart (fq565-uart-run-with-shell (fq468-uart-rx-input-window n start envs) shell
                                       *fq565-uart-initial-with-serializer*))
       (lock (fq565-board-lock-run history '(0 0 0))))
    (fq565-uart-modeled-step-from-lock-state
     uart lock (third (fq565-uart-shell-service-without-active-at k outs)))))

(local
 (defthm fq565-uart-step-selection-clock-from-reset-is-natural
   (implies (and (natp reset) (natp n))
            (natp (+ (+ 2 reset) (* 2 n))))
   :rule-classes nil))

(defthm fq565-g50-the-reset-and-lock-rooted-uart-model-identifies-the-sampled-step-offer-and-acceptance
  (b* ((outs (fq468-outputs envs initst))
       (start (+ 2 reset))
       (k (+ start (* 2 n))))
    (implies (and (natp n) (natp reset) (fq565-uart-shell-with-lock-reset-clock reset envs outs)
                  (fq565-uart-shell-with-lock-window n start envs outs)
                  (fq565-uart-shell-with-lock-clock k envs outs))
             (equal (fq565-uart-native-step-at k outs)
                    (fq565-uart-lock-rooted-step-selection reset n envs outs))))
  :hints (("Goal"
           :use (fq565-uart-step-selection-clock-from-reset-is-natural
                 fq565-g50-uart-shell-history-uses-activation-derived-from-board-reset
                 fq565-g50-uart-control-and-handshakes-follow-from-reset-rx-and-native-shell-history
                 (:instance fq565-uart-defined-lock-and-bridge-determine-the-native-step
                   (k (+ (+ 2 reset) (* 2 n)))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(fq565-uart-lock-rooted-step-selection fq565-uart-shell-with-lock-reset-clock))
           :do-not-induct t))
  :rule-classes nil)
