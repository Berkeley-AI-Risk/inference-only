(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-kv-stage-paired-ports ()
  (let* ((p "u_machine.u_machine.u_six_layers.u_datapath.")
         (cache (concatenate 'string p "u_kv_cache."))
         (key (concatenate 'string p "u_key_state."))
         (value (concatenate 'string p "u_value_state."))
         (rst (concatenate 'string p "rst_n")))
    `(defsvtv$ fq468-kv-stage-paired-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,rst rst-low :cond rst-low-c :output rst-low-seen)
          (,(concatenate 'string p "engine_state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string p "current_stage_q") stage :cond stage-c :output stage-seen)
          (,(concatenate 'string p "current_layer_q") layer :cond layer-c :output layer-seen)
          (,(concatenate 'string p "current_position_q") position :cond pos-c :output pos-seen)
          (,(concatenate 'string p "key_exponent_q") key-exp :cond ke-c :output ke-seen)
          (,(concatenate 'string p "value_exponent_q") value-exp :cond ve-c :output ve-seen)
          (,(concatenate 'string p "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string p "fault_q") fault :cond fault-c :output fault-seen)
          (,(concatenate 'string p "service_start_seen_q") started :cond started-c :output started-seen)
          (,(concatenate 'string p "kv_read_valid_q") pending :cond pending-c :output pending-seen)
          (,(concatenate 'string p "input_done_q") done :cond done-c :output done-seen)
          (,(concatenate 'string p "input_index_q") row :cond row-c :output row-seen)
          (,(concatenate 'string p "kv_stage_begin_ready") begin-ready :cond br-c :output br-seen)
          (,(concatenate 'string p "kv_stage_payload_ready") pair-ready :cond pr-c :output pr-seen)
          (,(concatenate 'string p "key_ram_read_data") key-word :cond kw-c :output kw-seen)
          (,(concatenate 'string p "value_ram_read_data") value-word :cond vw-c :output vw-seen))
         :outputs
         ((,(concatenate 'string cache "stage_begin_valid_i") begin-valid)
          (,(concatenate 'string cache "stage_layer_i") stage-layer)
          (,(concatenate 'string cache "stage_position_i") stage-position)
          (,(concatenate 'string cache "stage_key_exponents_i") stage-key-exp)
          (,(concatenate 'string cache "stage_value_exponents_i") stage-value-exp)
          (,(concatenate 'string cache "stage_payload_valid_i") pair-valid)
          (,(concatenate 'string cache "stage_coordinate_i") pair-row)
          (,(concatenate 'string cache "stage_key_i") pair-key)
          (,(concatenate 'string cache "stage_value_i") pair-value)
          (,(concatenate 'string cache "stage_last_i") pair-last)
          (,(concatenate 'string key "private_read_enable_i") key-read)
          (,(concatenate 'string key "private_read_address_i") key-row)
          (,(concatenate 'string value "private_read_enable_i") value-read)
          (,(concatenate 'string value "private_read_address_i") value-row)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,rst rst-rise :cond rst-rise-c :output rst-rise-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,rst rst-after :cond rst-after-c :output rst-after-seen))
         :outputs
         ((,(concatenate 'string p "service_start_seen_q") next-started)
          (,(concatenate 'string p "kv_read_valid_q") next-pending)
          (,(concatenate 'string p "input_done_q") next-done)
          (,(concatenate 'string p "input_index_q") next-row)))))))

(fq468-define-kv-stage-paired-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-kv-stage-paired-data)
 (make-event
  '(def-svtv-refinement fq468-kv-stage-paired-ports fq468-kv-stage-paired-data
     :svtv-spec fq468-kv-stage-paired-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))

 (make-event
  '(def-svtv-generalized-thm fq468-kv-stage-paired-clock-algebra
     :svtv fq468-kv-stage-paired-ports :svtv-spec fq468-kv-stage-paired-spec
     :input-vars () :spec-override-vars ()
     :override-vars (started pending done row begin-ready pair-ready)
     :override-var-bindings ((rst-low 1) (rst-rise 1) (rst-after 1) (phase 4) (stage 6)
                             (clear 0) (fault 0))
     :unsigned-byte-hyps t
     :output-vars (begin-valid pair-valid pair-last key-read key-row value-read value-row
                   next-started next-pending next-done next-row)
     :hyp (< row 128)
     :concl (let* ((begin (equal started 0))
                   (send (and (equal started 1) (equal done 0) (equal pending 1)))
                   (read (and (equal started 1) (equal done 0) (equal pending 0)))
                   (take (and send (equal pair-ready 1)))
                   (last (equal row 127)))
              (and (equal begin-valid (if begin 1 0))
                   (equal pair-valid (if send 1 0))
                   (equal pair-last (if last 1 0))
                   (equal key-read (if read 1 0)) (equal value-read (if read 1 0))
                   (equal key-row (if read row 0)) (equal value-row (if read row 0))
                   (equal next-started (if (and begin (equal begin-ready 1)) 1 started))
                   (equal next-pending (cond (read 1) (take 0) (t pending)))
                   (equal next-done (if (and take last) 1 done))
                   (equal next-row (if (and take (not last)) (+ 1 row) row))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-stage-routes-one-descriptor-and-one-pending-pair
     :svtv-spec-thmname fq468-kv-stage-paired-clock-algebra
     :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-kv-stage-position-port-algebra
     :svtv fq468-kv-stage-paired-ports :svtv-spec fq468-kv-stage-paired-spec
     :input-vars () :spec-override-vars () :override-vars (position)
     :unsigned-byte-hyps t :output-vars (stage-position)
     :concl (equal stage-position position)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-stage-position-port-zero-extends-the-live-position
     :svtv-spec-thmname fq468-kv-stage-position-port-algebra
     :eliminate-override-vars :all :rule-classes nil)))
