(in-package "SV")

(include-book "kv-guard-hash-control-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-o-residual-sequence-ports ()
  (let* ((p "u_machine.u_machine.u_six_layers.u_sequence.")
         (reset (concatenate 'string p "rst_n"))
         (wires '(("clear_i" clear clear-c clear-seen nil)
                  ("protocol_fault" protocol protocol-c protocol-seen nil)
                  ("fault_q" fault fault-c fault-seen nil)
                  ("private_stage_ready_i" ready ready-c ready-seen nil)
                  ("private_stage_done_i" retired retired-c retired-seen nil)))
         (regs '(("state_q" phase phase-c phase-seen next-phase)
                 ("stage_q" stage stage-c stage-seen next-stage)
                 ("layer_q" layer layer-c layer-seen next-layer)
                 ("position_q" position position-c position-seen next-position))))
    `(defsvtv$ fq468-o-residual-sequence-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides ((,reset reset-low :cond reset-low-c :output reset-low-seen)
                     ,@(fq468-kv-hash-register-ports p wires nil)
                     ,@(fq468-kv-hash-register-ports p regs nil))
         :outputs ((,(concatenate 'string p "private_stage_valid_o") valid)
                   (,(concatenate 'string p "private_stage_o") offered-stage)
                   (,(concatenate 'string p "private_layer_o") offered-layer)
                   (,(concatenate 'string p "private_position_o") offered-position)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,reset reset-rise :cond reset-rise-c :output reset-rise-seen)
                     (,(concatenate 'string p "clear_i") clear-rise :cond clear-rise-c :output clear-rise-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,reset reset-after :cond reset-after-c :output reset-after-seen))
         :outputs ,(fq468-kv-hash-register-ports p regs t))))))

(fq468-define-o-residual-sequence-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-o-residual-sequence-data)
 (make-event
  '(def-svtv-refinement fq468-o-residual-sequence-ports fq468-o-residual-sequence-data
     :svtv-spec fq468-o-residual-sequence-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-o-sequence-retires-to-residual-algebra
     :svtv fq468-o-residual-sequence-ports :svtv-spec fq468-o-residual-sequence-spec
     :input-vars () :spec-override-vars () :override-vars (layer position retired)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                             (clear 0) (clear-rise 0) (protocol 0) (fault 0) (phase 3) (stage 8))
     :unsigned-byte-hyps t :hyp (< layer 6)
     :output-vars (valid next-phase next-stage next-layer next-position)
     :concl (and (equal valid 0) (equal next-phase (if (equal retired 1) 2 3))
                 (equal next-stage (if (equal retired 1) 9 8))
                 (equal next-layer layer) (equal next-position position))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-sequencer-advances-from-o-to-the-owned-residual-command
     :svtv-spec-thmname fq468-o-sequence-retires-to-residual-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-residual-sequence-issues-stage-algebra
     :svtv fq468-o-residual-sequence-ports :svtv-spec fq468-o-residual-sequence-spec
     :input-vars () :spec-override-vars () :override-vars (layer position ready)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                             (clear 0) (clear-rise 0) (protocol 0) (fault 0) (retired 0) (phase 2) (stage 9))
     :unsigned-byte-hyps t :hyp (< layer 6)
     :output-vars (valid next-phase next-stage next-layer next-position)
     :concl (and (equal valid 1) (equal next-phase (if (equal ready 1) 3 2))
                 (equal next-stage 9) (equal next-layer layer) (equal next-position position))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-sequencer-holds-residual-command-until-datapath-acceptance
     :svtv-spec-thmname fq468-residual-sequence-issues-stage-algebra
     :eliminate-override-vars :all :rule-classes nil)))
