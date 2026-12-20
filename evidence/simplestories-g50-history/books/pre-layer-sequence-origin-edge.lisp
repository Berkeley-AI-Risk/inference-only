(in-package "SV")

(include-book "pre-rms-offer-gates" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (defattach fgl::fgl-satlink-config hc-checked-solver))
(value-triple (acl2::tshell-ensure))

(defsvtv$ fq565-shell-before-layer-start-ports :design *g50-board-design*
  :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
  :stages
  ((:label sample
    :overrides (("u_machine.u_machine.u_token_shell.state_q"
                 shell-phase :cond shell-phase-test :output shell-phase-seen))
    :outputs (("u_machine.u_machine.u_six_layers.u_sequence.start_valid_i" sequence-start)
              ("u_machine.u_machine.u_six_layers.u_datapath.private_head_start_valid_i" head-offer)))))

(def-svtv-data-export fq565-shell-before-layer-start-data)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-refinement fq565-shell-before-layer-start-ports fq565-shell-before-layer-start-data
     :svtv-spec fq565-shell-before-layer-start-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq565-shell-phase-before-layer-start-algebra
     :svtv fq565-shell-before-layer-start-ports :svtv-spec fq565-shell-before-layer-start-spec
     :input-vars () :spec-override-vars () :override-vars (shell-phase)
     :unsigned-byte-hyps t :hyp (and (not (equal shell-phase 5)) (not (equal shell-phase 16)))
     :output-vars (sequence-start head-offer)
     :concl (and (equal sequence-start 0) (equal head-offer 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq565-g50-shell-outside-layer-and-head-start-closes-both-starts
     :svtv-spec-thmname fq565-shell-phase-before-layer-start-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq565-sequence-without-an-owner-does-not-offer-a-stage-algebra
     :svtv fq565-datapath-offer-gate-ports :svtv-spec fq565-datapath-offer-gate-spec
     :input-vars () :spec-override-vars () :override-vars (sequence-phase)
     :unsigned-byte-hyps t :hyp (member-equal sequence-phase '(0 7))
     :output-vars (stage-offer) :concl (equal stage-offer 0)))
 (make-event
  '(def-svtv-to-fsm-thm fq565-g50-idle-or-failed-sequencer-cannot-offer-a-datapath-stage
     :svtv-spec-thmname fq565-sequence-without-an-owner-does-not-offer-a-stage-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq565-sampled-clear-revokes-the-sequence-phase-algebra
     :svtv fq468-layer-sequence-ingress-ports :svtv-spec fq468-layer-sequence-ingress-spec
     :input-vars () :spec-override-vars () :override-vars (clear-rise protocol fault)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1) (clear-low 1))
     :unsigned-byte-hyps t :output-vars (next-phase)
     :concl (member-equal next-phase '(0 7))))
 (make-event
  '(def-svtv-to-fsm-thm fq565-g50-sampled-clear-leaves-the-sequencer-idle-or-failed
     :svtv-spec-thmname fq565-sampled-clear-revokes-the-sequence-phase-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq565-sequencer-no-start-preserves-nonownership-algebra
     :svtv fq468-layer-sequence-ingress-ports :svtv-spec fq468-layer-sequence-ingress-spec
     :input-vars () :spec-override-vars () :override-vars (phase protocol fault)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                             (clear-low 0) (clear-rise 0) (start 0))
     :unsigned-byte-hyps t :hyp (member-equal phase '(0 7))
     :output-vars (next-phase) :concl (member-equal next-phase '(0 7))))
 (make-event
  '(def-svtv-to-fsm-thm fq565-g50-without-a-layer-start-the-sequencer-remains-idle-or-failed
     :svtv-spec-thmname fq565-sequencer-no-start-preserves-nonownership-algebra
     :eliminate-override-vars :all :rule-classes nil)))
