(in-package "SV")
(include-book "q-operand-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))
(acl2::set-rewrite-stack-limit 20000)
(defun frsa-word (mem i) (loghead 16 (ash mem (- (* 16 (- 255 i))))))
(defsvtv$ frsa-edge :design *g50-board-design* :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages ((:label low :inputs (("core_clk_i" 0))
 :overrides (("u_machine.u_machine.u_token_shell.u_final_rmsnorm.rst_n" rms-reset :cond rms-reset-test :output rms-reset-seen)
("u_machine.u_machine.u_token_shell.u_final_rmsnorm.clear_i" clear :cond clear-test :output clear-seen)
("u_machine.u_machine.u_token_shell.u_final_rmsnorm.model_lock_i" lock :cond lock-test :output lock-seen)
("u_machine.u_machine.u_token_shell.u_final_rmsnorm.result_ready_i" result-ready :cond result-ready-test :output result-ready-seen)
("u_machine.u_machine.u_token_shell.u_final_rmsnorm.done_ready_i" done-ready :cond done-ready-test :output done-ready-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.state_q" phase :cond phase-test :output phase-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.compute_cycles_q" ticks :cond ticks-test :output ticks-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.range_fault_o" fault :cond fault-test :output fault-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.upstream_fault_i" up :cond up-test :output up-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.start_valid_i" start :cond start-test :output start-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.input_valid_i" offer :cond offer-test :output offer-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.norm_fault" nerr :cond nerr-test :output nerr-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.sqrt_response_valid" sqv :cond sqv-test :output sqv-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.div_response_valid" dv :cond dv-test :output dv-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.norm_result_valid" nv :cond nv-test :output nv-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.norm_done_valid" nd :cond nd-test :output nd-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.square_sum_q" sum :cond sum-test :output sum-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.lane_index_q" idx :cond idx-test :output idx-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.vector_read_q" word :cond word-test :output word-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.dsp_product0" acc-product :cond product-test :output product)
("u_machine.u_machine.u_token_shell.u_final_rmsnorm.input_exponent_q" exponent :cond exponent-test :output exponent-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.vector_mem_q" memory :cond memory-test :output memory-seen))
 :outputs (("u_machine.u_machine.u_token_shell.u_final_rmsnorm.vector_read_enable" rd)
           ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.vector_write_enable" wr)))
 (:label rising :inputs (("core_clk_i" 1)) :overrides (("u_machine.u_machine.u_token_shell.u_final_rmsnorm.rst_n" rise-reset :cond rise-reset-test :output rise-reset-seen)
("u_machine.u_machine.u_token_shell.u_final_rmsnorm.clear_i" rise-clear :cond rise-clear-test :output rise-clear-seen)
("u_machine.u_machine.u_token_shell.u_final_rmsnorm.model_lock_i" rise-lock :cond rise-lock-test :output rise-lock-seen)))
 (:label after :inputs (("core_clk_i" 0)) :overrides (("u_machine.u_machine.u_token_shell.u_final_rmsnorm.rst_n" after-reset :cond after-reset-test :output after-reset-seen)) :outputs (("u_machine.u_machine.u_token_shell.u_final_rmsnorm.state_q" nextphase)
           ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.square_sum_q" nextsum)
           ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.lane_index_q" nextidx)
           ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.range_fault_o" nextfault)
           ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.vector_read_q" nextword)
           ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.input_exponent_q" next-exponent)
           ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.vector_mem_q" nextmem)))))
(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export frsa-data)
 (make-event '(def-svtv-refinement frsa-edge frsa-data :svtv-spec frsa-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event '(def-svtv-generalized-thm frsa-read-control-algebra :svtv frsa-edge :svtv-spec frsa-spec
    :input-vars () :override-vars (rms-reset clear lock rise-reset rise-clear rise-lock after-reset ticks fault up start offer nerr sqv dv nv nd result-ready done-ready phase sum idx) :spec-override-vars () :unsigned-byte-hyps t
    :output-vars (nextphase nextsum nextidx nextfault) :hyp (and (equal rms-reset 1) (equal clear 0) (equal lock 1) (equal rise-reset 1) (equal rise-clear 0) (equal rise-lock 1) (equal after-reset 1) (< ticks 1999999) (equal fault 0) (equal up 0) (equal start 0) (equal offer 0) (equal nerr 0) (equal sqv 0) (equal dv 0) (equal nv 0) (equal nd 0) (equal phase 2))
    :concl (and (equal nextphase 3) (equal nextsum sum) (equal nextidx idx) (equal nextfault 0))))
 (make-event '(def-svtv-to-fsm-thm frsa-read-control :svtv-spec-thmname frsa-read-control-algebra :eliminate-override-vars :all :rule-classes nil))

 (make-event '(def-svtv-generalized-thm frsa-signed-square-product-algebra
    :svtv frsa-edge :svtv-spec frsa-spec
    :input-vars () :override-vars (word) :override-var-bindings ((phase 3))
    :spec-override-vars () :unsigned-byte-hyps t :output-vars (product)
    :concl (equal product (* (logext 16 word) (logext 16 word)))))
 (make-event '(def-svtv-to-fsm-thm frsa-signed-square-product
    :svtv-spec-thmname frsa-signed-square-product-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (make-event '(def-svtv-generalized-thm frsa-accumulate-square-product-algebra
    :svtv frsa-edge :svtv-spec frsa-spec
    :input-vars () :override-vars (rms-reset clear lock rise-reset rise-clear rise-lock after-reset ticks fault up start offer nerr sqv dv nv nd result-ready done-ready phase sum idx acc-product)
    :spec-override-vars () :unsigned-byte-hyps t :output-vars (nextphase nextsum nextidx nextfault)
    :hyp (and (equal rms-reset 1) (equal clear 0) (equal lock 1) (equal rise-reset 1) (equal rise-clear 0) (equal rise-lock 1) (equal after-reset 1) (< ticks 1999999) (equal fault 0) (equal up 0)
              (equal start 0) (equal offer 0) (equal nerr 0) (equal sqv 0) (equal dv 0)
              (equal nv 0) (equal nd 0) (equal phase 3)
              (unsigned-byte-p 31 acc-product) (< (+ sum acc-product) (expt 2 38)))
    :concl (and (equal nextsum (+ sum acc-product)) (equal nextfault 0)
                (equal nextphase (if (equal idx 255) 4 2))
                (equal nextidx (if (equal idx 255) 255 (+ 1 idx))))))
 (make-event '(def-svtv-to-fsm-thm frsa-accumulate-square-product
    :svtv-spec-thmname frsa-accumulate-square-product-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (make-event '(def-svtv-generalized-thm frsa-register-selected-word-algebra :svtv frsa-edge :svtv-spec frsa-spec
    :input-vars () :override-vars (phase idx memory) :spec-override-vars () :unsigned-byte-hyps t
    :output-vars (wr rd nextword nextmem) :hyp (equal phase 2)
    :concl (and (equal wr 0) (equal rd 1) (equal nextmem memory) (equal nextword (frsa-word memory idx)))))
 (make-event '(def-svtv-to-fsm-thm frsa-register-selected-word :svtv-spec-thmname frsa-register-selected-word-algebra :eliminate-override-vars :all :rule-classes nil))
 (make-event '(def-svtv-generalized-thm frsa-scan-does-not-write-algebra :svtv frsa-edge :svtv-spec frsa-spec
    :input-vars () :override-vars (phase idx memory) :spec-override-vars () :unsigned-byte-hyps t
    :output-vars (wr nextmem) :hyp (or (equal phase 2) (equal phase 3))
    :concl (and (equal wr 0) (equal nextmem memory))))
 (make-event '(def-svtv-to-fsm-thm frsa-scan-does-not-write :svtv-spec-thmname frsa-scan-does-not-write-algebra :eliminate-override-vars :all :rule-classes nil))
 (make-event '(def-svtv-generalized-thm frsa-scan-preserves-exponent-algebra
    :svtv frsa-edge :svtv-spec frsa-spec
    :input-vars () :override-vars (rms-reset clear lock rise-reset rise-clear rise-lock after-reset phase exponent)
    :spec-override-vars () :unsigned-byte-hyps t :output-vars (next-exponent)
    :hyp (and (equal rms-reset 1) (equal clear 0) (equal lock 1) (equal rise-reset 1) (equal rise-clear 0) (equal rise-lock 1) (equal after-reset 1) (or (equal phase 2) (equal phase 3)))
    :concl (equal next-exponent exponent)))
 (make-event '(def-svtv-to-fsm-thm frsa-scan-preserves-exponent
    :svtv-spec-thmname frsa-scan-preserves-exponent-algebra
    :eliminate-override-vars :all :rule-classes nil))
)
