(in-package "SV")

(include-book "embedding-frame-buffer-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defmacro fq468-define-rms-exponent-view ()
  (let* ((shell "u_machine.u_machine.u_token_shell.")
         (sequence "u_machine.u_machine.u_six_layers.u_sequence.")
         (datapath "u_machine.u_machine.u_six_layers.u_datapath.")
         (rms (concatenate 'string datapath "u_rmsnorm.")))
    `(defsvtv$ fq468-rms-exponent-edge :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string shell "embedding_exponent_q")
           retained-exponent :cond retained-exponent-test :output shell-exponent))
         :outputs
         ((,(concatenate 'string shell "legal_embed_result_retire") shell-result)
          (,(concatenate 'string shell "capture_index_q") shell-row)
          (,(concatenate 'string sequence "start_fire") sequence-start)
          (,(concatenate 'string sequence "input_exponent_q") sequence-exponent)
          (,(concatenate 'string datapath "stage_accept") datapath-start)
          (,(concatenate 'string datapath "transaction_seen_q") transaction-seen)
          (,(concatenate 'string datapath "private_stage_i") stage)
          (,(concatenate 'string datapath "private_layer_i") layer)
          (,(concatenate 'string datapath "hidden_exponent_q") hidden-exponent)
          (,(concatenate 'string rms "start_valid_i") rms-start-valid)
          (,(concatenate 'string rms "start_ready_o") rms-start-ready)
          (,(concatenate 'string rms "input_exponent_q") rms-exponent)))))))

(fq468-define-rms-exponent-view)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-rms-exponent-edge-data)
 (make-event
  '(def-svtv-refinement fq468-rms-exponent-edge fq468-rms-exponent-edge-data
    :svtv-spec fq468-rms-exponent-edge-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm)))
