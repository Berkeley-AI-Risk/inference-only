(in-package "SV")

(include-book "rms-q-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-qkv-rms-source-view ()
  (let* ((dp "u_machine.u_machine.u_six_layers.u_datapath.")
         (projection (concatenate 'string dp "u_projection.")))
    `(defsvtv$ fq468-qkv-rms-source :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string dp "engine_state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string dp "current_stage_q") stage :cond stage-c :output stage-seen)
          (,(concatenate 'string dp "fault_q") fault :cond fault-c :output fault-seen)
          (,(concatenate 'string dp "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string dp "input_index_q") index :cond index-c :output index-seen)
          (,(concatenate 'string dp "input_done_q") done :cond done-c :output done-seen)
          (,(concatenate 'string dp "service_start_seen_q") started :cond started-c :output started-seen)
          (,(concatenate 'string dp "norm_start_seen_q") normalizing :cond norm-c :output norm-seen)
          (,(concatenate 'string dp "rms_read_valid_q") pending :cond pending-c :output pending-seen)
          (,(concatenate 'string dp "rms_exponent_q") exponent :cond exp-c :output exponent-seen))
         :outputs
         ((,(concatenate 'string dp "rms_ram_read_enable") rms-read)
          (,(concatenate 'string dp "rms_ram_read_address") rms-address)
          (,(concatenate 'string dp "projection_activation_valid") activation-valid)
          (,(concatenate 'string dp "projection_activation_last") activation-last)
          (,(concatenate 'string dp "projection_job") job)
          (,(concatenate 'string projection "activation_exponent_i") activation-exponent)))))))

(fq468-define-qkv-rms-source-view)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-generalized-thm fq468-qkv-rms-word-mux-algebra
     :svtv fq468-rms-route-edge :svtv-spec fq468-rms-route-spec
     :input-vars () :spec-override-vars () :override-vars (stage scratch-word)
     :override-var-bindings ((engine 2) (fault 0) (clear 0))
     :unsigned-byte-hyps t :output-vars (q-input)
     :hyp (member-equal stage '(1 2 3))
     :concl (equal q-input scratch-word)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-qkv-mux-selects-the-physical-rms-latch
     :svtv-spec-thmname fq468-qkv-rms-word-mux-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (def-svtv-data-export fq468-qkv-rms-source-data)
 (make-event
  '(def-svtv-refinement fq468-qkv-rms-source fq468-qkv-rms-source-data
     :svtv-spec fq468-qkv-rms-source-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-qkv-rms-source-control-algebra
     :svtv fq468-qkv-rms-source :svtv-spec fq468-qkv-rms-source-spec
     :input-vars () :spec-override-vars ()
     :override-vars (stage index done started normalizing pending)
     :override-var-bindings ((phase 2) (fault 0) (clear 0))
     :unsigned-byte-hyps t :output-vars (job rms-read rms-address activation-valid activation-last)
     :hyp (member-equal stage '(1 2 3))
     :concl
     (let* ((open (and (equal started 1) (equal normalizing 1) (equal done 0)))
            (read (and open (equal pending 0))))
       (and (equal job (- stage 1))
            (equal rms-read (if read 1 0))
            (equal rms-address (if read (loghead 8 index) 0))
            (equal activation-valid (if (and open (equal pending 1)) 1 0))
            (equal activation-last (if (equal index 255) 1 0))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-qkv-requests-each-rms-word-before-offering-it
     :svtv-spec-thmname fq468-qkv-rms-source-control-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-qkv-rms-source-exponent-algebra
     :svtv fq468-qkv-rms-source :svtv-spec fq468-qkv-rms-source-spec
     :input-vars () :spec-override-vars () :override-vars (stage exponent)
     :override-var-bindings ((phase 2))
     :unsigned-byte-hyps t :output-vars (activation-exponent)
     :hyp (member-equal stage '(1 2 3))
     :concl (equal activation-exponent exponent)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-qkv-mux-selects-the-retained-rms-exponent
     :svtv-spec-thmname fq468-qkv-rms-source-exponent-algebra
     :eliminate-override-vars :all :rule-classes nil)))
