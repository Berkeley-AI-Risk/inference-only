(in-package "SV")

(include-book "embedding-layer-zero-ingress-exponent-latches" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defsvtv$ fq468-layer-zero-exponent-wire-edge :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_machine.u_token_shell.embedding_exponent_q" shell :cond shell-test :output shell-seen)
    ("u_machine.u_machine.u_six_layers.u_sequence.input_exponent_q"
     sequence :cond sequence-test :output sequence-seen))
   :outputs
   (("u_machine.u_machine.u_six_layers.u_sequence.input_exponent_i" sequence-input)
    ("u_machine.u_machine.u_six_layers.u_datapath.private_initial_exponent_i" datapath-input)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-layer-zero-exponent-wire-edge-data)
 (make-event
  '(def-svtv-refinement fq468-layer-zero-exponent-wire-edge fq468-layer-zero-exponent-wire-edge-data
    :svtv-spec fq468-layer-zero-exponent-wire-edge-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-shell-embedding-exponent-propagates-to-sequence-algebra
    :svtv fq468-layer-zero-exponent-wire-edge :svtv-spec fq468-layer-zero-exponent-wire-edge-spec
    :input-vars () :spec-override-vars () :override-vars (shell)
    :unsigned-byte-hyps t :output-vars (sequence-input)
    :concl (equal sequence-input shell)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-shell-exponent-wire-reaches-the-sequencer
    :svtv-spec-thmname fq468-shell-embedding-exponent-propagates-to-sequence-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-sequence-exponent-propagates-to-datapath-algebra
    :svtv fq468-layer-zero-exponent-wire-edge :svtv-spec fq468-layer-zero-exponent-wire-edge-spec
    :input-vars () :spec-override-vars () :override-vars (sequence)
    :unsigned-byte-hyps t :output-vars (datapath-input)
    :concl (equal datapath-input sequence)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-sequencer-exponent-wire-reaches-the-datapath
    :svtv-spec-thmname fq468-sequence-exponent-propagates-to-datapath-algebra
    :eliminate-override-vars :all :rule-classes nil)))
