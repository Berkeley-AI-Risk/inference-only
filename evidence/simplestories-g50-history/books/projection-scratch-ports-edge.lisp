(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-qkv-scratch-ports ()
  (let ((p "u_machine.u_machine.u_six_layers.u_datapath."))
    `(defsvtv$ fq468-qkv-scratch-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label sample :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string p "engine_state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string p "current_stage_q") stage :cond stage-c :output stage-seen)
          (,(concatenate 'string p "fault_q") fault :cond fault-c :output fault-seen)
          (,(concatenate 'string p "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string p "model_lock_i") lock :cond lock-c :output lock-seen)
          (,(concatenate 'string p "child_fault") child-fault :cond cf-c :output cf-seen)
          (,(concatenate 'string p "upstream_fault_i") upstream-fault :cond uf-c :output uf-seen)
          (,(concatenate 'string p "output_index_q") cursor :cond cursor-c :output cursor-seen)
          (,(concatenate 'string p "norm_result_valid") valid :cond valid-c :output valid-seen)
          (,(concatenate 'string p "norm_result_ready") ready :cond ready-c :output ready-seen)
          (,(concatenate 'string p "norm_result_index") row :cond row-c :output row-seen)
          (,(concatenate 'string p "norm_result_mantissa") word :cond word-c :output word-seen)
          (,(concatenate 'string p "norm_result_last") last-row :cond last-c :output last-seen)
          (,(concatenate 'string p "rope_phase_q") rotary-phase :cond rp-c :output rp-seen)
          (,(concatenate 'string p "rope_head_q") head :cond head-c :output head-seen)
          (,(concatenate 'string p "rope_half_q") half :cond half-c :output half-seen))
         :outputs
         ((,(concatenate 'string p "u_query_state.private_write_enable_i") q-write)
          (,(concatenate 'string p "u_query_state.private_write_address_i") q-write-row)
          (,(concatenate 'string p "u_query_state.private_write_data_i") q-write-word)
          (,(concatenate 'string p "u_key_state.private_write_enable_i") k-write)
          (,(concatenate 'string p "u_key_state.private_write_address_i") k-write-row)
          (,(concatenate 'string p "u_key_state.private_write_data_i") k-write-word)
          (,(concatenate 'string p "u_value_state.private_write_enable_i") v-write)
          (,(concatenate 'string p "u_value_state.private_write_address_i") v-write-row)
          (,(concatenate 'string p "u_value_state.private_write_data_i") v-write-word)
          (,(concatenate 'string p "u_query_state.private_read_enable_i") q-read)
          (,(concatenate 'string p "u_query_state.private_read_address_i") q-read-row)
          (,(concatenate 'string p "u_key_state.private_read_enable_i") k-read)
          (,(concatenate 'string p "u_key_state.private_read_address_i") k-read-row)))))))

(fq468-define-qkv-scratch-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-qkv-scratch-data)
 (make-event
  '(def-svtv-refinement fq468-qkv-scratch-ports fq468-qkv-scratch-data
     :svtv-spec fq468-qkv-scratch-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))

 (make-event
  '(def-svtv-generalized-thm fq468-qkv-scratch-result-route-algebra
     :svtv fq468-qkv-scratch-ports :svtv-spec fq468-qkv-scratch-spec
     :input-vars () :spec-override-vars ()
     :override-vars (phase stage fault clear lock child-fault upstream-fault cursor valid ready row last-row)
     :unsigned-byte-hyps t
     :output-vars (q-write k-write v-write)
     :hyp (or (and (equal phase 2) (member-equal stage '(1 2 3)))
              (and (equal phase 3) (member-equal stage '(4 5))))
     :concl (let ((write (and (equal fault 0) (equal clear 0) (equal lock 1)
                              (equal child-fault 0) (equal upstream-fault 0)
                              (equal valid 1) (equal ready 1) (equal row cursor)
                              (equal last-row (if (equal cursor (if (member-equal stage '(1 4)) 255 127)) 1 0)))))
              (and (equal q-write (if (and write (member-equal stage '(1 4))) 1 0))
                   (equal k-write (if (and write (member-equal stage '(2 5))) 1 0))
                   (equal v-write (if (and write (equal stage 3)) 1 0))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-qkv-write-selects-the-qualified-normalized-result
     :svtv-spec-thmname fq468-qkv-scratch-result-route-algebra
     :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-qkv-scratch-rotary-read-algebra
     :svtv fq468-qkv-scratch-ports :svtv-spec fq468-qkv-scratch-spec
     :input-vars () :spec-override-vars ()
     :override-vars (phase stage fault clear rotary-phase head half)
     :unsigned-byte-hyps t
     :output-vars (q-read q-read-row k-read k-read-row)
     :hyp (and (equal phase 3) (or (equal stage 4) (and (equal stage 5) (< head 2))))
     :concl (let* ((read (and (equal fault 0) (equal clear 0)
                             (or (equal rotary-phase 9) (equal rotary-phase 11))))
                   (address (+ (* 64 head) half (if (equal rotary-phase 11) 32 0)))
                   (query (and read (equal stage 4)))
                   (key (and read (equal stage 5))))
              (and (equal q-read (if query 1 0))
                   (equal k-read (if key 1 0))
                   (equal q-read-row (if query address 0))
                   (equal k-read-row (if key address 0))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-rotary-reads-the-selected-scratch-pair-addresses
     :svtv-spec-thmname fq468-qkv-scratch-rotary-read-algebra
     :eliminate-override-vars :all :rule-classes nil)))
