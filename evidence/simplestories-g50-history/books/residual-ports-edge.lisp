(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-residual-ports ()
  (let* ((p "u_machine.u_machine.u_six_layers.u_datapath.")
         (hidden (concatenate 'string p "u_hidden_state."))
         (branch (concatenate 'string p "u_output_scratch."))
         (lane (concatenate 'string p "u_elementwise_lane."))
         (norm (concatenate 'string p "u_normalizer.")))
    `(defsvtv$ fq468-residual-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label sample :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string p "engine_state_q") engine :cond engine-c :output state-seen)
          (,(concatenate 'string p "current_stage_q") stage :cond stage-c :output stage-seen)
          (,(concatenate 'string p "elem_phase_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string p "fault_q") fault :cond fault-c :output fault-seen)
          (,(concatenate 'string p "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string p "elem_index_q") index :cond index-c :output index-seen)
          (,(concatenate 'string p "hidden_ram_read_data") hword :cond hw-c :output hw-seen)
          (,(concatenate 'string p "output_ram_read_data") bword :cond bw-c :output bw-seen)
          (,(concatenate 'string p "hidden_exponent_q") hexp :cond he-c :output he-seen)
          (,(concatenate 'string p "output_exponent_q") bexp :cond be-c :output be-seen)
          (,(concatenate 'string p "lane_result_valid") valid :cond valid-c :output valid-seen)
          (,(concatenate 'string p "lane_raw0") raw :cond raw-c :output raw-seen)
          (,(concatenate 'string p "lane_source_exponent") source-exp :cond exp-c :output exp-seen)
          (,(concatenate 'string p "norm_input_ready") ready :cond ready-c :output ready-seen))
         :outputs
         ((,(concatenate 'string hidden "private_read_enable_i") hread)
          (,(concatenate 'string hidden "private_read_address_i") hrow)
          (,(concatenate 'string branch "private_read_enable_i") bread)
          (,(concatenate 'string branch "private_read_address_i") brow)
          (,(concatenate 'string lane "request_valid_i") lane-request)
          (,(concatenate 'string lane "operation_i") op)
          (,(concatenate 'string lane "first_i") first-word)
          (,(concatenate 'string lane "second_i") second-word)
          (,(concatenate 'string lane "first_exponent_i") first-exp)
          (,(concatenate 'string lane "second_exponent_i") second-exp)
          (,(concatenate 'string lane "common_exponent_i") common)
          (,(concatenate 'string lane "target_exponent_i") safety)
          (,(concatenate 'string lane "result_ready_i") lane-ready)
          (,(concatenate 'string norm "input_valid_i") input-valid)
          (,(concatenate 'string norm "input_row_index_i") input-index)
          (,(concatenate 'string norm "input_raw_i") input-raw)
          (,(concatenate 'string norm "input_source_exponent_i") input-exp)
          (,(concatenate 'string norm "input_last_i") input-last)))))))

(fq468-define-residual-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-residual-ports-data)
 (make-event
  '(def-svtv-refinement fq468-residual-ports fq468-residual-ports-data
     :svtv-spec fq468-residual-ports-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-residual-paired-read-and-request-algebra
     :svtv fq468-residual-ports :svtv-spec fq468-residual-ports-spec
     :input-vars () :spec-override-vars ()
     :override-vars (stage phase index hword bword hexp bexp)
     :override-var-bindings ((engine 6) (fault 0) (clear 0))
     :unsigned-byte-hyps t
     :output-vars (hread bread lane-request op first-word second-word first-exp second-exp common safety)
     :hyp (member-equal stage '(9 15))
     :concl
     (let* ((read (equal phase 1))
            (e (max (logext 8 hexp) (logext 8 bexp))))
       (and (equal hread (if read 1 0))
            (equal bread (if read 1 0))
            (equal lane-request (if (equal phase 4) 1 0))
            (equal op 3)
            (equal first-word hword) (equal second-word bword)
            (equal first-exp hexp) (equal second-exp bexp)
            (equal common (loghead 8 e))
            (equal safety (loghead 8 (if (< e 31) (+ 1 e) 31)))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-residual-reads-both-words-and-admits-the-paired-operands
     :svtv-spec-thmname fq468-residual-paired-read-and-request-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-residual-selected-read-addresses-algebra
     :svtv fq468-residual-ports :svtv-spec fq468-residual-ports-spec
     :input-vars () :spec-override-vars () :override-vars (stage index)
     :override-var-bindings ((engine 6) (phase 1) (fault 0) (clear 0))
     :unsigned-byte-hyps t :output-vars (hrow brow)
     :hyp (member-equal stage '(9 15))
     :concl (and (equal hrow (loghead 8 index)) (equal brow (loghead 8 index)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-residual-reads-the-matched-scratch-addresses
     :svtv-spec-thmname fq468-residual-selected-read-addresses-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-residual-raw-normalizer-seam-algebra
     :svtv fq468-residual-ports :svtv-spec fq468-residual-ports-spec
     :input-vars () :spec-override-vars ()
     :override-vars (stage index valid raw source-exp ready)
     :override-var-bindings ((engine 6) (phase 5) (fault 0) (clear 0))
     :unsigned-byte-hyps t
     :output-vars (lane-ready input-valid input-index input-raw input-exp input-last)
     :hyp (member-equal stage '(9 15))
     :concl (and (equal lane-ready ready) (equal input-valid valid)
                 (equal input-index index) (equal input-raw raw) (equal input-exp source-exp)
                 (equal input-last (if (equal index 255) 1 0)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-residual-normalizer-receives-the-lane-raw-and-original-exponent
     :svtv-spec-thmname fq468-residual-raw-normalizer-seam-algebra
     :eliminate-override-vars :all :rule-classes nil)))
