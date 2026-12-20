(in-package "SV")

(include-book "layer-sequence-ingress-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
(local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defsvtv$ fq468-shell-layer-ingress-wires :design *g50-board-design*
  :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
  :stages
  ((:label low :inputs (("core_clk_i" 0))
    :overrides
    (("u_machine.u_machine.u_token_shell.private_layer_start_valid_o"
      offer :cond offer-c :output offer-seen)
     ("u_machine.u_machine.u_token_shell.replay_position_q"
      position :cond position-c :output position-seen)
     ("u_machine.u_machine.u_token_shell.embedding_exponent_q"
      exponent :cond exponent-c :output exponent-seen)
     ("u_machine.u_machine.u_six_layers.datapath_busy"
      busy :cond busy-c :output busy-seen)
     ("u_machine.u_machine.u_six_layers.private_head_start_valid_i"
      head :cond head-c :output head-seen)
     ("u_machine.u_machine.u_token_shell.private_layer_input_valid_o"
      valid :cond valid-c :output valid-seen)
     ("u_machine.u_machine.u_token_shell.stream_index_q"
      row :cond row-c :output row-seen)
     ("u_machine.u_machine.u_token_shell.embedding_read_q"
      word :cond word-c :output word-seen))
    :outputs
    (("u_machine.u_machine.u_six_layers.u_sequence.start_valid_i" start)
     ("u_machine.u_machine.u_six_layers.u_sequence.fixed_position_i" supplied-position)
     ("u_machine.u_machine.u_six_layers.u_sequence.input_exponent_i" supplied-exponent)
     ("u_machine.u_machine.u_six_layers.u_sequence.input_valid_i" ingress-valid)
     ("u_machine.u_machine.u_six_layers.u_sequence.input_index_i" ingress-row)
     ("u_machine.u_machine.u_six_layers.u_sequence.input_last_i" ingress-last)
     ("u_machine.u_machine.u_six_layers.u_sequence.input_mantissa_i" ingress-word)))))

(def-svtv-data-export fq468-shell-layer-ingress-wires-data)
(make-event
 '(def-svtv-refinement fq468-shell-layer-ingress-wires fq468-shell-layer-ingress-wires-data
    :svtv-spec fq468-shell-layer-ingress-wires-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
(make-event
 '(def-svtv-generalized-thm fq468-shell-semantic-start-wiring-algebra
    :svtv fq468-shell-layer-ingress-wires :svtv-spec fq468-shell-layer-ingress-wires-spec
    :input-vars () :spec-override-vars () :override-vars (offer position exponent busy head)
    :unsigned-byte-hyps t :output-vars (start supplied-position supplied-exponent)
    :concl (and (equal start (if (and (equal offer 1) (equal busy 0) (equal head 0)) 1 0))
                (equal supplied-position (loghead 11 position))
                (equal supplied-exponent exponent))))
(make-event
 '(def-svtv-to-fsm-thm fq468-g50-shell-start-offer-and-descriptor-drive-the-semantic-ingress
    :svtv-spec-thmname fq468-shell-semantic-start-wiring-algebra
    :eliminate-override-vars :all :rule-classes nil))
(make-event
 '(def-svtv-generalized-thm fq468-shell-semantic-row-wiring-algebra
    :svtv fq468-shell-layer-ingress-wires :svtv-spec fq468-shell-layer-ingress-wires-spec
    :input-vars () :spec-override-vars () :override-vars (row word)
    :unsigned-byte-hyps t :output-vars (ingress-row ingress-last ingress-word)
    :concl (and (equal ingress-row row)
                (equal ingress-last (if (equal row 255) 1 0))
                (equal ingress-word word))))
(make-event
 '(def-svtv-to-fsm-thm fq468-g50-shell-row-and-marker-drive-the-actual-sequencer-input
    :svtv-spec-thmname fq468-shell-semantic-row-wiring-algebra
    :eliminate-override-vars :all :rule-classes nil))

(defthm fq468-g50-shell-row-valid-and-sequencer-ingress-valid-share-the-physical-signal
  (let ((map (fq468-shell-layer-ingress-wires-fsm-output-map)))
    (equal (cadr (hons-get 'ingress-valid map))
           (cadr (hons-get 'valid-seen map))))
  :hints (("Goal" :in-theory (enable (:e fq468-shell-layer-ingress-wires-fsm-output-map))
           :do-not-induct t))
  :rule-classes nil)
