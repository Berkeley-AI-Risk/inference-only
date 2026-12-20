(in-package "SV")

(include-book "kv-write-calendar" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-kv-write-shadow-ports ()
  (let ((p "u_machine.u_machine.u_six_layers.u_datapath.u_kv_cache."))
    `(defsvtv$ fq468-kv-write-shadow-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string p "state_q") cache-state :cond state-c :output state-seen)
          (,(concatenate 'string p "live") live :cond live-c :output live-seen)
          (,(concatenate 'string p "pending_layer_q") layer :cond layer-c :output layer-seen)
          (,(concatenate 'string p "pending_position_q") position :cond position-c :output position-seen)
          (,(concatenate 'string p "write_head_q") head :cond head-c :output head-seen)
          (,(concatenate 'string p "write_word_q") word :cond word-c :output word-seen))
         :outputs
         ((,(concatenate 'string p "write_mapper_command_valid") mapper-valid)
          (,(concatenate 'string p "write_mapper_direction") mapper-direction)
          (,(concatenate 'string p "write_mapper_reject") mapper-reject)
          (,(concatenate 'string p "kv_write_req_valid_o") request-valid)
          (,(concatenate 'string p "kv_write_req_layer_o") request-layer)
          (,(concatenate 'string p "kv_write_req_position_o") request-position)
          (,(concatenate 'string p "kv_write_req_head_o") request-head)
          (,(concatenate 'string p "kv_write_req_row_word_o") request-word)
          (,(concatenate 'string p "kv_write_req_shadow_address_o") shadow)))))))

(fq468-define-kv-write-shadow-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-kv-write-shadow-data)
 (make-event
  '(def-svtv-refinement fq468-kv-write-shadow-ports fq468-kv-write-shadow-data
     :svtv-spec fq468-kv-write-shadow-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-kv-write-shadow-algebra
     :svtv fq468-kv-write-shadow-ports :svtv-spec fq468-kv-write-shadow-spec
     :input-vars () :spec-override-vars () :override-vars (layer position head word)
     :override-var-bindings ((cache-state 2) (live 1))
     :unsigned-byte-hyps t
     :output-vars (mapper-valid mapper-direction mapper-reject request-valid
                   request-layer request-position request-head request-word shadow)
     :hyp (and (< layer 6) (< position 2048) (< word 9))
     :enable (fq468-kv-write-shadow-address)
     :concl (and (equal mapper-valid 1) (equal mapper-direction 1) (equal mapper-reject 0)
                 (equal request-valid 1)
                 (equal request-layer layer) (equal request-position position)
                 (equal request-head head) (equal request-word word)
                 (equal shadow (fq468-kv-write-shadow-address layer position head word)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-write-mapper-encodes-the-typed-descriptor
     :svtv-spec-thmname fq468-kv-write-shadow-algebra
     :eliminate-override-vars :all :rule-classes nil)))
