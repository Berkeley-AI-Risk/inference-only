(in-package "SV")

(include-book "initial-rms-sequence-transfer" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (defattach fgl::fgl-satlink-config hc-checked-solver))
(value-triple (acl2::tshell-ensure))

(defsvtv$ fq565-datapath-offer-gate-ports :design *g50-board-design*
  :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
  :stages
  ((:label sample
    :overrides
    (("u_machine.u_machine.u_token_shell.state_q"
      shell-phase :cond shell-phase-test :output shell-phase-seen)
     ("u_machine.u_machine.u_six_layers.u_sequence.state_q"
      sequence-phase :cond sequence-phase-test :output sequence-phase-seen)
     ("u_machine.u_machine.u_token_shell.private_layer_start_valid_o"
      layer-offer :cond layer-offer-test :output layer-offer-seen))
    :outputs
    (("u_machine.u_machine.u_six_layers.u_datapath.private_stage_valid_i" stage-offer)
     ("u_machine.u_machine.u_six_layers.u_datapath.private_head_start_valid_i" head-offer)))))

(def-svtv-data-export fq565-datapath-offer-gate-data)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-refinement fq565-datapath-offer-gate-ports fq565-datapath-offer-gate-data
     :svtv-spec fq565-datapath-offer-gate-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq565-idle-or-ingress-stage-gate-algebra
     :svtv fq565-datapath-offer-gate-ports :svtv-spec fq565-datapath-offer-gate-spec
     :input-vars () :spec-override-vars () :override-vars (sequence-phase)
     :unsigned-byte-hyps t :hyp (member-equal sequence-phase '(0 1))
     :output-vars (stage-offer) :concl (equal stage-offer 0)))
 (make-event
  '(def-svtv-to-fsm-thm fq565-g50-sequencer-idle-or-ingress-closes-the-datapath-stage-offer
     :svtv-spec-thmname fq565-idle-or-ingress-stage-gate-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq565-busy-sequence-head-gate-algebra
     :svtv fq565-datapath-offer-gate-ports :svtv-spec fq565-datapath-offer-gate-spec
     :input-vars () :spec-override-vars () :override-vars (sequence-phase)
     :unsigned-byte-hyps t :hyp (member-equal sequence-phase '(1 2))
     :output-vars (head-offer) :concl (equal head-offer 0)))
 (make-event
  '(def-svtv-to-fsm-thm fq565-g50-sequencer-ingress-or-stage-offer-closes-the-datapath-head-offer
     :svtv-spec-thmname fq565-busy-sequence-head-gate-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq565-shell-phase-head-gate-algebra
     :svtv fq565-datapath-offer-gate-ports :svtv-spec fq565-datapath-offer-gate-spec
     :input-vars () :spec-override-vars () :override-vars (shell-phase)
     :unsigned-byte-hyps t :hyp (not (equal shell-phase 16))
     :output-vars (head-offer) :concl (equal head-offer 0)))
 (make-event
  '(def-svtv-to-fsm-thm fq565-g50-shell-outside-head-start-closes-the-datapath-head-offer
     :svtv-spec-thmname fq565-shell-phase-head-gate-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq565-shell-layer-offer-head-gate-algebra
     :svtv fq565-datapath-offer-gate-ports :svtv-spec fq565-datapath-offer-gate-spec
     :input-vars () :spec-override-vars () :override-vars ()
     :override-var-bindings ((layer-offer 1))
     :output-vars (head-offer) :concl (equal head-offer 0)))
 (make-event
  '(def-svtv-to-fsm-thm fq565-g50-shell-layer-start-offer-closes-the-datapath-head-offer
     :svtv-spec-thmname fq565-shell-layer-offer-head-gate-algebra
     :eliminate-override-vars :all :rule-classes nil)))
