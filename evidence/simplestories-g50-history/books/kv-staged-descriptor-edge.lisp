(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-kv-staged-descriptor-ports ()
  (let* ((datapath "u_machine.u_machine.u_six_layers.u_datapath.")
         (p (concatenate 'string datapath "u_kv_cache.")))
    `(defsvtv$ fq468-kv-staged-descriptor-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string p "reset_n") reset :cond reset-c :output reset-seen)
          (,(concatenate 'string p "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string p "terminal_fault_event") terminal :cond terminal-c :output terminal-seen)
          (,(concatenate 'string p "state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string p "stage_begin_valid_i") valid :cond valid-c :output valid-seen)
          (,(concatenate 'string p "stage_begin_ready_o") ready :cond ready-c :output ready-seen)
          (,(concatenate 'string p "stage_begin_legal") legal :cond legal-c :output legal-seen)
          (,(concatenate 'string p "stage_layer_i") layer :cond layer-c :output layer-seen)
          (,(concatenate 'string p "stage_position_i") position :cond position-c :output position-seen)
          (,(concatenate 'string datapath "key_exponent_q") key-code :cond key-c :output key-code-seen)
          (,(concatenate 'string datapath "value_exponent_q") value-code :cond value-c :output value-code-seen)
          (,(concatenate 'string p "pending_layer_q") saved-layer :cond saved-layer-c :output saved-layer-seen)
          (,(concatenate 'string p "pending_position_q") saved-position :cond saved-position-c :output saved-position-seen)
          (,(concatenate 'string p "pending_key_exponents_q") saved-key :cond saved-key-c :output saved-key-seen)
          (,(concatenate 'string p "pending_value_exponents_q") saved-value :cond saved-value-c :output saved-value-seen))
         :outputs
         ((,(concatenate 'string p "stage_key_exponents_i") key-seen)
          (,(concatenate 'string p "stage_value_exponents_i") value-seen)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides
         ((,(concatenate 'string p "reset_n") rise-reset :cond rise-reset-c :output rise-reset-seen)
          (,(concatenate 'string p "clear_i") rise-clear :cond rise-clear-c :output rise-clear-seen)
          (,(concatenate 'string p "terminal_fault_event") rise-terminal :cond rise-terminal-c :output rise-terminal-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,(concatenate 'string p "reset_n") after-reset :cond after-reset-c :output after-reset-seen))
         :outputs
         ((,(concatenate 'string p "state_q") next-phase)
          (,(concatenate 'string p "expected_coordinate_q") next-row)
          (,(concatenate 'string p "pending_layer_q") next-layer)
          (,(concatenate 'string p "pending_position_q") next-position)
          (,(concatenate 'string p "pending_key_exponents_q") next-key)
          (,(concatenate 'string p "pending_value_exponents_q") next-value)))))))

(fq468-define-kv-staged-descriptor-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-kv-staged-descriptor-data)
 (make-event
  '(def-svtv-refinement fq468-kv-staged-descriptor-ports fq468-kv-staged-descriptor-data
     :svtv-spec fq468-kv-staged-descriptor-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-kv-stage-begin-descriptor-algebra
     :svtv fq468-kv-staged-descriptor-ports :svtv-spec fq468-kv-staged-descriptor-spec
     :input-vars () :spec-override-vars () :override-vars (layer position key-code value-code)
     :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1) (clear 0) (terminal 0)
                             (rise-clear 0) (rise-terminal 0)
                             (phase 0) (valid 1) (ready 1) (legal 1))
     :unsigned-byte-hyps t
     :output-vars (next-phase next-row next-layer next-position next-key next-value)
     :concl (and (equal next-phase 1) (equal next-row 0)
                 (equal next-layer layer) (equal next-position position)
                 (equal next-key (logapp 8 key-code key-code))
                 (equal next-value (logapp 8 value-code value-code)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-legal-cache-stage-begin-captures-the-physical-descriptor
     :svtv-spec-thmname fq468-kv-stage-begin-descriptor-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-kv-staged-descriptor-retention-algebra
     :svtv fq468-kv-staged-descriptor-ports :svtv-spec fq468-kv-staged-descriptor-spec
     :input-vars () :spec-override-vars ()
     :override-vars (phase saved-layer saved-position saved-key saved-value)
     :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1) (clear 0) (rise-clear 0))
     :unsigned-byte-hyps t :hyp (member-equal phase '(1 2 3))
     :output-vars (next-layer next-position next-key next-value)
     :concl (and (equal next-layer saved-layer) (equal next-position saved-position)
                 (equal next-key saved-key) (equal next-value saved-value))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-cache-staging-and-write-clocks-retain-the-physical-descriptor
     :svtv-spec-thmname fq468-kv-staged-descriptor-retention-algebra
     :eliminate-override-vars :all :rule-classes nil)))
