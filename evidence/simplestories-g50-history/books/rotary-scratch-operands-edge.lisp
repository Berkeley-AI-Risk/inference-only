(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-rotary-scratch-operands ()
  (let* ((p "u_machine.u_machine.u_six_layers.u_datapath.")
         (lane (concatenate 'string p "u_elementwise_lane.u_fixed_elementwise_product_compact_lane.")))
    `(defsvtv$ fq468-rotary-scratch-operands :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string p "rst_n") reset :cond reset-c :output reset-seen)
          (,(concatenate 'string p "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string p "fault_q") fault :cond fault-c :output fault-seen)
          (,(concatenate 'string p "engine_state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string p "current_stage_q") stage :cond stage-c :output stage-seen)
          (,(concatenate 'string p "rope_phase_q") rotary-phase :cond rp-c :output rp-seen)
          (,(concatenate 'string p "norm_start_seen_q") started :cond started-c :output started-seen)
          (,(concatenate 'string p "norm_result_valid") result-valid :cond result-c :output result-seen)
          (,(concatenate 'string p "rope_operand0_q") op0 :cond op0-c :output op0-seen)
          (,(concatenate 'string p "rope_operand1_q") op1 :cond op1-c :output op1-seen)
          (,(concatenate 'string p "query_ram_read_data") q-word :cond qw-c :output qw-seen)
          (,(concatenate 'string p "key_ram_read_data") k-word :cond kw-c :output kw-seen)
          (,(concatenate 'string p "query_exponent_q") q-exp :cond qe-c :output qe-seen)
          (,(concatenate 'string p "key_exponent_q") k-exp :cond ke-c :output ke-seen)
          (,(concatenate 'string lane "request_ready_o") ready :cond ready-c :output ready-seen))
         :outputs
         ((,(concatenate 'string lane "request_valid_i") lane-valid)
          (,(concatenate 'string lane "operation_i") lane-operation)
          (,(concatenate 'string lane "first_i") lane-first)
          (,(concatenate 'string lane "second_i") lane-second)
          (,(concatenate 'string lane "first_exponent_i") lane-exponent)
          (,(concatenate 'string lane "cosine_i") lane-cosine)
          (,(concatenate 'string lane "sine_i") lane-sine)
          (,(concatenate 'string p "rope_cosine_q") cosine-seen)
          (,(concatenate 'string p "rope_sine_q") sine-seen)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides
         ((,(concatenate 'string p "rst_n") rr :cond rr-c :output rr-seen)
          (,(concatenate 'string p "clear_i") rc :cond rc-c :output rc-seen)
          (,(concatenate 'string p "norm_result_valid") rise-result :cond rise-result-c :output rise-result-seen)
          (,(concatenate 'string p "query_ram_read_data") rise-q-word :cond rqw-c :output rqw-seen)
          (,(concatenate 'string p "key_ram_read_data") rise-k-word :cond rkw-c :output rkw-seen)
          (,(concatenate 'string lane "request_ready_o") rise-ready :cond rready-c :output rready-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,(concatenate 'string p "rst_n") ra :cond ra-c :output ra-seen))
         :outputs
         ((,(concatenate 'string p "rope_phase_q") next-rp)
          (,(concatenate 'string p "rope_operand0_q") next-op0)
          (,(concatenate 'string p "rope_operand1_q") next-op1)
          (,(concatenate 'string p "query_exponent_q") next-q-exp)
          (,(concatenate 'string p "key_exponent_q") next-k-exp)))))))

(fq468-define-rotary-scratch-operands)

(defmacro fq468-define-rotary-scratch-capture (kind stage word rise-word)
  (let ((algebra (intern-in-package-of-symbol
                  (concatenate 'string "FQ468-ROTARY-" (symbol-name kind) "-CAPTURE-ALGEBRA") 'fq468))
        (edge (intern-in-package-of-symbol
                (concatenate 'string "FQ468-G50-ROTARY-CAPTURES-THE-" (symbol-name kind) "-SCRATCH-OPERAND") 'fq468)))
    `(progn
       (make-event
        '(def-svtv-generalized-thm ,algebra
           :svtv fq468-rotary-scratch-operands :svtv-spec fq468-rotary-scratch-operands-spec
           :input-vars () :spec-override-vars () :override-vars (rotary-phase op0 op1 ,word q-exp k-exp)
           :override-var-bindings ((phase 3) (stage ,stage) (reset 1) (rr 1) (ra 1) (clear 0) (rc 0) (fault 0)
                                   (started 1) (result-valid 0) (rise-result 0) (,rise-word ,word))
           :unsigned-byte-hyps t
           :output-vars (next-rp next-op0 next-op1 next-q-exp next-k-exp)
           :hyp (member-equal rotary-phase '(10 12))
           :concl (and (equal next-rp (if (equal rotary-phase 10) 11 5))
                        (equal next-op0 (if (equal rotary-phase 10) ,word op0))
                        (equal next-op1 (if (equal rotary-phase 12) ,word op1))
                        (equal next-q-exp q-exp) (equal next-k-exp k-exp))))
       (make-event
        '(def-svtv-to-fsm-thm ,edge :svtv-spec-thmname ,algebra
           :eliminate-override-vars :all :rule-classes nil)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-rotary-scratch-operands-data)
 (make-event '(def-svtv-refinement fq468-rotary-scratch-operands fq468-rotary-scratch-operands-data
               :svtv-spec fq468-rotary-scratch-operands-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (fq468-define-rotary-scratch-capture query 4 q-word rise-q-word)
 (fq468-define-rotary-scratch-capture key 5 k-word rise-k-word)
 (make-event
  '(def-svtv-generalized-thm fq468-rotary-operand-hold-algebra
     :svtv fq468-rotary-scratch-operands :svtv-spec fq468-rotary-scratch-operands-spec
     :input-vars () :spec-override-vars ()
     :override-vars (stage rotary-phase op0 op1 q-exp k-exp ready)
     :override-var-bindings ((phase 3) (reset 1) (rr 1) (ra 1) (clear 0) (rc 0) (fault 0)
                             (started 1) (result-valid 0) (rise-result 0)
                             (rise-ready ready))
     :unsigned-byte-hyps t
     :output-vars (next-rp next-op0 next-op1 next-q-exp next-k-exp)
     :hyp (and (member-equal stage '(4 5)) (member-equal rotary-phase '(9 11 5)))
     :concl (and (equal next-rp (if (equal rotary-phase 5) (if (equal ready 1) 6 5)
                                (+ 1 rotary-phase)))
                  (equal next-op0 op0) (equal next-op1 op1)
                  (equal next-q-exp q-exp) (equal next-k-exp k-exp))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-rotary-request-clocks-preserve-registered-operands
     :svtv-spec-thmname fq468-rotary-operand-hold-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-rotary-lane-selected-input-algebra
     :svtv fq468-rotary-scratch-operands :svtv-spec fq468-rotary-scratch-operands-spec
     :input-vars () :spec-override-vars ()
     :override-vars (stage op0 op1 q-exp k-exp)
     :override-var-bindings ((phase 3) (rotary-phase 5) (clear 0) (fault 0))
     :unsigned-byte-hyps t :output-vars (lane-valid lane-operation lane-first lane-second lane-exponent)
     :hyp (member-equal stage '(4 5))
     :concl (and (equal lane-valid 1) (equal lane-operation 0)
                  (equal lane-first op0) (equal lane-second op1)
                  (equal lane-exponent (if (equal stage 4) q-exp k-exp)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-rotary-request-presents-the-selected-scratch-pair-and-exponent
     :svtv-spec-thmname fq468-rotary-lane-selected-input-algebra
     :eliminate-override-vars :all :rule-classes nil)))
