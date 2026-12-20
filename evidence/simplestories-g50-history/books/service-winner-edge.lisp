(in-package "SV")

(include-book "step-reachability-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))

; Read the selector handshake without overriding it for the gating proof.
; For the register equations a separate cut samples that very same wire.
(defmacro fq684-define-winner-ports ()
  (let* ((p "u_machine.u_machine.u_token_shell.")
         (rst (concatenate 'string p "rst_n"))
         (registers '(("state_q" phase phase-c phase-seen next-phase)
                     ("winner_seen_q" saved saved-c seen next-seen)
                     ("winner_token_q" held-token held-c held next-held)
                     ("generated_token_q" result result-c generated next-generated)))
         (contacts '(("argmax_winner_token" offered offer-c offer nil)
                     ("winner_transfer" take-winner xfer-c xfer nil)
                     ("head_done_seen_q" done-saved done-saved-c done-seen nil)
                     ("head_done_transfer" head-done head-done-c head-done-seen nil)
                     ("private_head_result_valid_i" extra-row extra-row-c extra-row-seen nil)
                     ("argmax_start_valid" argmax-valid argmax-valid-c argmax-valid-seen nil)
                     ("argmax_start_ready" argmax-ready argmax-ready-c argmax-ready-seen nil)
                     ("tape_count_q" tape tape-c tape-seen nil)
                     ("committed_count_q" committed committed-c committed-seen nil)
                     ("ddr_owner_q" owner owner-c owner-seen nil)
                     ("last_hidden_valid_q" hidden hidden-c hidden-seen nil)
                     ("model_lock_i" locked locked-c locked-seen nil)
                     ("committed_prefixes_match" matching matching-c matching-seen nil)
                     ("append_valid_i" append-valid append-valid-c append-valid-seen nil)
                     ("step_valid_i" step-valid step-valid-c step-valid-seen nil)
                     ("clear_i" clear clear-c clear-seen nil)
                     ("fail_q" fail fail-c fail-seen nil)
                     ("upstream_fault_i" upstream upstream-c upstream-seen nil)
                     ("child_fault" child child-c child-seen nil)
                     ("lock_fault" lock-fault lock-fault-c lock-fault-seen nil)
                     ("watchdog_fault" watchdog watchdog-c watchdog-seen nil)
                     ("public_protocol_fault" public-fault public-fault-c public-fault-seen nil)
                     ("private_protocol_fault" private-fault private-fault-c private-fault-seen nil))))
    `(defsvtv$ fq684-win-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides ((,rst reset-low :cond reset-low-c :output reset-low-seen)
                     ,@(fq468-kv-hash-register-ports p registers nil)
                     ,@(fq468-kv-hash-register-ports p contacts nil))
         :outputs ((,(concatenate 'string p "head_terminals_complete") complete)
                   (,(concatenate 'string p "completing_winner") winner)
                   (,(concatenate 'string p "step_transfer") step-take)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,rst reset-rise :cond reset-rise-c :output reset-rise-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,rst reset-after :cond reset-after-c :output reset-after-seen))
         :outputs ,(fq468-kv-hash-register-ports p registers t))))))

(fq684-define-winner-ports)
(def-svtv-data-export fq684-win-data)

(defund fq684-win-registers (phase step-take saved held-token offered take-winner result
                             complete winner extra-row tape next-seen next-held next-generated)
  (and (equal winner (if (equal saved 1) held-token offered))
       (implies (and (equal phase 0) (equal step-take 1)) (equal next-seen 0))
       (implies (and (<= 1 phase) (<= phase 20) (equal saved 0)) (equal next-seen 0))
       (implies (and (equal phase 21) (equal complete 1))
                (or (equal saved 1) (equal take-winner 1)))
       (implies (and (equal phase 21) (equal complete 0) (equal extra-row 0))
                (and (equal next-seen (if (or (equal saved 1) (equal take-winner 1)) 1 0))
                     (equal next-held (if (equal take-winner 1) offered held-token))))
       (implies (and (equal phase 21) (equal complete 1) (equal extra-row 0)
                     (< tape 2049) (< winner 4019))
                (equal next-generated winner))
       (implies (equal phase 22) (equal next-generated result))))

(defund fq684-win-retirement (next-phase extra-row complete winner tape)
  (and (implies (equal next-phase 21)
                (and (equal extra-row 0) (equal complete 0)))
       (implies (equal next-phase 22)
                (and (equal extra-row 0) (equal complete 1)
                     (< winner 4019) (< tape 2049)))))

(encapsulate nil
 (local (defattach fgl::fgl-satlink-config hc-checked-solver))
 (local (value-triple (acl2::tshell-ensure)))
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (local (fgl::add-fgl-rewrites fq684-win-registers fq684-win-retirement))
 (make-event
  '(def-svtv-refinement fq684-win-ports fq684-win-data
     :svtv-spec fq684-win-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq684-win-gate-algebra
     :svtv fq684-win-ports :svtv-spec fq684-win-spec
     :input-vars () :spec-override-vars () :override-vars (phase saved)
     :unsigned-byte-hyps t :output-vars (xfer)
     :hyp (or (not (equal phase 21)) (equal saved 1))
     :concl (equal xfer 0)
     :lemma-args (:rule-classes nil) :rule-classes nil))
 (make-event
  '(def-svtv-to-fsm-thm fq684-win-g50-closed-transfer
     :svtv-spec-thmname fq684-win-gate-algebra :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq684-win-register-algebra
     :svtv fq684-win-ports :svtv-spec fq684-win-spec
     :input-vars () :spec-override-vars ()
     :override-vars (phase owner locked upstream child matching append-valid step-valid
                     committed tape hidden done-saved head-done extra-row argmax-valid argmax-ready
                     saved held-token offered take-winner result)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1) (clear 0) (fail 0))
     :unsigned-byte-hyps t :output-vars (step-take complete winner next-seen next-held next-generated)
     :hyp (implies (equal phase 0) (equal owner 0))
     :concl (fq684-win-registers phase step-take saved held-token offered take-winner result
                                 complete winner extra-row tape next-seen next-held next-generated)
     :lemma-args (:rule-classes nil) :rule-classes nil))
 (make-event
  '(def-svtv-to-fsm-thm fq684-win-g50-register-equations
     :svtv-spec-thmname fq684-win-register-algebra :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq684-win-retire-algebra
     :svtv fq684-win-ports :svtv-spec fq684-win-spec
     :input-vars () :spec-override-vars ()
     :override-vars (upstream child lock-fault watchdog public-fault private-fault
                     tape done-saved head-done extra-row saved held-token offered take-winner)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1) (clear 0) (fail 0)
                             (phase 21))
     :unsigned-byte-hyps t :output-vars (complete winner next-phase)
     :concl (fq684-win-retirement next-phase extra-row complete winner tape)
     :lemma-args (:rule-classes nil) :rule-classes nil))
 (make-event
  '(def-svtv-to-fsm-thm fq684-win-g50-terminal-equations
     :svtv-spec-thmname fq684-win-retire-algebra :eliminate-override-vars :all :rule-classes nil)))

(defund fq684-win-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq684-win-ports-fsm-output-map))) (nth k outs)))

(defund fq684-win-clock-p (k envs outs)
  (and (fq676-clock-p k envs outs)
       (unsigned-byte-p 1 (fq684-win-pin 'seen k outs))
       (unsigned-byte-p 1 (fq684-win-pin 'done-seen k outs))
       (unsigned-byte-p 1 (fq684-win-pin 'xfer k outs))
       (unsigned-byte-p 12 (fq684-win-pin 'held k outs))
       (unsigned-byte-p 12 (fq684-win-pin 'offer k outs))
       (unsigned-byte-p 12 (fq684-win-pin 'generated k outs))))

(local
 (defthm fq684-win-register-widths
   (implies (fq676-reached-p k outs)
            (and (unsigned-byte-p 5 (fq676-pin 'phase-seen k outs))
                 (unsigned-byte-p 1 (fq676-pin 'owner-seen k outs))
                 (implies (equal (fq676-pin 'phase-seen k outs) 0)
                          (equal (fq676-pin 'owner-seen k outs) 0))
                 (unsigned-byte-p 12 (fq676-pin 'committed-seen k outs))
                 (unsigned-byte-p 12 (fq676-pin 'tape-seen k outs))))
   :hints (("Goal" :in-theory (enable fq676-reached-p fq676-shell-invariant)))
   :rule-classes nil))

(defthm fq684-win-g50-transfer-is-once-at-terminals
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq676-reached-p k outs) (fq684-win-clock-p k envs outs)
                  (equal (fq684-win-pin 'xfer k outs) 1))
             (and (equal (fq676-pin 'phase-seen k outs) 21)
                  (equal (fq684-win-pin 'seen k outs) 0))))
  :hints (("Goal"
           :use ((:instance fq684-win-register-widths (outs (fq468-outputs envs initst)))
                 (:instance fq684-win-g50-closed-transfer (base-cycle k)))
           :in-theory (e/d (fq684-win-clock-p fq676-clock-p fq676-pin fq684-win-pin
                            fq468-clock fq468-outputs (:e fq676-step-ports-fsm-output-map)
                            (:e fq684-win-ports-fsm-output-map) (:e fq684-win-spec)
                            (:e fq676-step-ports-fsm-constraints) unsigned-byte-p acl2::integer-range-p)
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take lhprobe-constraintlist-overridemux-eval
                            svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq684-win-g50-native-equations
   (let* ((outs (fq468-outputs envs initst))
          (after (+ 2 k))
          (phase (fq676-pin 'phase-seen k outs))
          (next-phase (fq676-pin 'phase-seen after outs))
          (complete (fq676-pin 'complete-seen k outs))
          (extra-row (fq676-pin 'extra-row-seen k outs))
          (winner (fq676-pin 'winner-seen k outs))
          (tape (fq676-pin 'tape-seen k outs)))
     (implies (and (fq676-reached-p k outs) (fq684-win-clock-p k envs outs)
                   (equal (fq676-pin 'reset-low-seen k outs) 1)
                   (equal (fq676-pin 'reset-rise-seen (+ 1 k) outs) 1)
                   (equal (fq676-pin 'reset-after-seen after outs) 1)
                   (equal (fq676-pin 'clear-low-seen k outs) 0)
                   (equal (fq676-pin 'fail-seen k outs) 0))
              (and (fq684-win-registers
                    phase (fq676-pin 'step-take k outs)
                    (fq684-win-pin 'seen k outs) (fq684-win-pin 'held k outs)
                    (fq684-win-pin 'offer k outs) (fq684-win-pin 'xfer k outs)
                    (fq684-win-pin 'generated k outs) complete winner extra-row tape
                    (fq684-win-pin 'seen after outs) (fq684-win-pin 'held after outs)
                    (fq684-win-pin 'generated after outs))
                   (implies (equal phase 21)
                            (fq684-win-retirement next-phase extra-row complete winner tape)))))
   :hints (("Goal"
            :use ((:instance fq684-win-register-widths (outs (fq468-outputs envs initst)))
                  (:instance fq684-win-g50-register-equations
                             (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                  (:instance fq684-win-g50-terminal-equations
                             (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
            :in-theory (e/d (fq684-win-clock-p fq676-clock-p fq676-pin fq684-win-pin
                             fq676-contacts-defined-p fq468-clock fq468-outputs
                             (:e fq676-step-ports-fsm-output-map) (:e fq684-win-ports-fsm-output-map)
                             (:e fq684-win-spec) (:e fq676-step-ports-fsm-constraints))
                            ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                             nth nthcdr take unsigned-byte-p lhprobe-constraintlist-overridemux-eval
                             svex-envlists-ovtestsimilar
                             (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq684-win-g50-one-edge
  (let* ((outs (fq468-outputs envs initst))
         (after (+ 2 k))
         (phase (fq676-pin 'phase-seen k outs))
         (next-phase (fq676-pin 'phase-seen after outs))
         (step-take (fq676-pin 'step-take k outs))
         (complete (fq676-pin 'complete-seen k outs))
         (extra-row (fq676-pin 'extra-row-seen k outs))
         (winner (fq676-pin 'winner-seen k outs))
         (tape (fq676-pin 'tape-seen k outs))
         (seen (fq684-win-pin 'seen k outs))
         (held (fq684-win-pin 'held k outs))
         (offer (fq684-win-pin 'offer k outs))
         (xfer (fq684-win-pin 'xfer k outs))
         (generated (fq684-win-pin 'generated k outs))
         (next-seen (fq684-win-pin 'seen after outs))
         (next-held (fq684-win-pin 'held after outs))
         (next-generated (fq684-win-pin 'generated after outs)))
    (implies (and (fq676-reached-p k outs) (fq684-win-clock-p k envs outs)
                  (equal (fq676-pin 'reset-low-seen k outs) 1)
                  (equal (fq676-pin 'reset-rise-seen (+ 1 k) outs) 1)
                  (equal (fq676-pin 'reset-after-seen after outs) 1)
                  (equal (fq676-pin 'clear-low-seen k outs) 0)
                  (equal (fq676-pin 'fail-seen k outs) 0))
             (and (equal winner (if (equal seen 1) held offer))
                  (implies (and (equal phase 0) (equal step-take 1)) (equal next-seen 0))
                  (implies (and (<= 1 phase) (<= phase 20) (equal seen 0)) (equal next-seen 0))
                  (implies (equal xfer 1) (and (equal phase 21) (equal seen 0)))
                  (implies (and (equal phase 21) (equal complete 1))
                           (or (equal seen 1) (equal xfer 1)))
                  (implies (and (equal phase 21) (equal complete 0) (equal extra-row 0))
                           (and (equal next-seen (if (or (equal seen 1) (equal xfer 1)) 1 0))
                                (equal next-held (if (equal xfer 1) offer held))))
                  (implies (and (equal phase 21) (equal complete 1) (equal extra-row 0)
                                (< tape 2049) (< winner 4019))
                           (equal next-generated winner))
                  (implies (and (equal phase 21) (equal next-phase 21))
                           (and (equal extra-row 0) (equal complete 0)))
                  (implies (and (equal phase 21) (equal next-phase 22))
                           (and (equal extra-row 0) (equal complete 1) (< winner 4019)
                                (< tape 2049) (equal next-generated winner)))
                  (implies (equal phase 22) (equal next-generated generated)))))
  :hints (("Goal"
           :use (fq684-win-g50-native-equations fq684-win-g50-transfer-is-once-at-terminals)
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(fq684-win-registers fq684-win-retirement))
           :do-not-induct t))
  :rule-classes nil)
