(in-package "SV")
(include-book "q-operand-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "rms-root-round" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))
(acl2::set-rewrite-stack-limit 20000)

(defsvtv$ fqrp-edge :design *g50-board-design* :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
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
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.sqrt_response_valid" rv :cond rv-test :output rv-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.div_response_valid" dv :cond dv-test :output dv-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.norm_result_valid" nv :cond nv-test :output nv-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.norm_done_valid" nd :cond nd-test :output nd-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.square_sum_q" total :cond total-test :output total-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.input_exponent_q" ex :cond ex-test :output ex-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.radicand_q" arg :cond arg-test :output arg-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.sqrt_request_ready" ready :cond ready-test :output ready-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.sqrt_response_result" result :cond result-test :output result-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.sqrt_response_fault" err :cond err-test :output err-seen))
 :outputs (("u_machine.u_machine.u_token_shell.u_final_rmsnorm.mean_square_wide" mean)
           ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.epsilon_integer" eps)
           ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.radicand_wide" wide)
           ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.sqrt_request_valid" request)
           ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.sqrt_response_ready" consume)))
 (:label rising :inputs (("core_clk_i" 1)) :overrides (("u_machine.u_machine.u_token_shell.u_final_rmsnorm.rst_n" rise-reset :cond rise-reset-test :output rise-reset-seen)
("u_machine.u_machine.u_token_shell.u_final_rmsnorm.clear_i" rise-clear :cond rise-clear-test :output rise-clear-seen)
("u_machine.u_machine.u_token_shell.u_final_rmsnorm.model_lock_i" rise-lock :cond rise-lock-test :output rise-lock-seen)))
 (:label after :inputs (("core_clk_i" 0)) :overrides (("u_machine.u_machine.u_token_shell.u_final_rmsnorm.rst_n" after-reset :cond after-reset-test :output after-reset-seen)) :outputs (("u_machine.u_machine.u_token_shell.u_final_rmsnorm.radicand_q" next-arg)
           ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.state_q" next-phase)
           ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.range_fault_o" next-fault)
           ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.rms_q" next-root)
           ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.lane_index_q" next-lane)))))
(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fqrp-data)
 (make-event '(def-svtv-refinement fqrp-edge fqrp-data :svtv-spec fqrp-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event '(def-svtv-generalized-thm fqrp-model-preparation-algebra :svtv fqrp-edge :svtv-spec fqrp-spec
    :input-vars () :override-vars (total ex) :spec-override-vars () :unsigned-byte-hyps t
    :output-vars (mean eps wide) :hyp (and (<= -32 (logext 8 ex)) (<= (logext 8 ex) 32))
    :concl (and (equal mean (acl2::rp-mean-bits total)) (equal eps (acl2::rp-epsilon-by-exponent (logext 8 ex))) (equal wide (max 1 (+ (acl2::rp-mean-bits total) (acl2::rp-epsilon-by-exponent (logext 8 ex))))) (unsigned-byte-p 45 wide) (< 0 wide))))
 (make-event '(def-svtv-to-fsm-thm fqrp-model-preparation :svtv-spec-thmname fqrp-model-preparation-algebra
                                    :eliminate-override-vars :all :rule-classes nil))
 (make-event '(def-svtv-generalized-thm fqrp-registered-argument-algebra :svtv fqrp-edge :svtv-spec fqrp-spec
    :input-vars () :override-vars (rms-reset clear lock rise-reset rise-clear rise-lock after-reset ticks fault up start offer nerr dv nv nd result-ready done-ready phase rv total ex) :spec-override-vars () :unsigned-byte-hyps t
    :output-vars (next-arg next-phase next-fault) :hyp (and (equal rms-reset 1) (equal clear 0) (equal lock 1) (equal rise-reset 1) (equal rise-clear 0) (equal rise-lock 1) (equal after-reset 1) (< ticks 1999999) (equal fault 0) (equal up 0) (equal start 0) (equal offer 0) (equal nerr 0) (equal dv 0) (equal nv 0) (equal nd 0) (equal phase 4) (equal rv 0) (<= -32 (logext 8 ex)) (<= (logext 8 ex) 32))
    :concl (and (equal next-arg (max 1 (+ (acl2::rp-mean-bits total) (acl2::rp-epsilon-by-exponent (logext 8 ex))))) (equal next-phase 5) (equal next-fault 0))))
 (make-event '(def-svtv-to-fsm-thm fqrp-registered-argument :svtv-spec-thmname fqrp-registered-argument-algebra
                                    :eliminate-override-vars :all :rule-classes nil))
 (make-event '(def-svtv-generalized-thm fqrp-issue-algebra :svtv fqrp-edge :svtv-spec fqrp-spec
    :input-vars () :override-vars (rms-reset clear lock rise-reset rise-clear rise-lock after-reset ticks fault up start offer nerr dv nv nd result-ready done-ready phase rv ready) :spec-override-vars () :unsigned-byte-hyps t
    :output-vars (request consume next-phase next-fault) :hyp (and (equal rms-reset 1) (equal clear 0) (equal lock 1) (equal rise-reset 1) (equal rise-clear 0) (equal rise-lock 1) (equal after-reset 1) (< ticks 1999999) (equal fault 0) (equal up 0) (equal start 0) (equal offer 0) (equal nerr 0) (equal dv 0) (equal nv 0) (equal nd 0) (equal phase 5) (equal rv 0) (equal ready 1))
    :concl (and (equal request 1) (equal consume 0) (equal next-phase 6) (equal next-fault 0))))
 (make-event '(def-svtv-to-fsm-thm fqrp-issue :svtv-spec-thmname fqrp-issue-algebra
                                    :eliminate-override-vars :all :rule-classes nil))
 (make-event '(def-svtv-generalized-thm fqrp-wait-algebra :svtv fqrp-edge :svtv-spec fqrp-spec
    :input-vars () :override-vars (rms-reset clear lock rise-reset rise-clear rise-lock after-reset ticks fault up start offer nerr dv nv nd result-ready done-ready phase rv) :spec-override-vars () :unsigned-byte-hyps t
    :output-vars (request consume next-phase next-fault) :hyp (and (equal rms-reset 1) (equal clear 0) (equal lock 1) (equal rise-reset 1) (equal rise-clear 0) (equal rise-lock 1) (equal after-reset 1) (< ticks 1999999) (equal fault 0) (equal up 0) (equal start 0) (equal offer 0) (equal nerr 0) (equal dv 0) (equal nv 0) (equal nd 0) (equal phase 6) (equal rv 0))
    :concl (and (equal request 0) (equal consume 1) (equal next-phase 6) (equal next-fault 0))))
 (make-event '(def-svtv-to-fsm-thm fqrp-wait :svtv-spec-thmname fqrp-wait-algebra
                                    :eliminate-override-vars :all :rule-classes nil))
 (make-event '(def-svtv-generalized-thm fqrp-retire-algebra :svtv fqrp-edge :svtv-spec fqrp-spec
    :input-vars () :override-vars (rms-reset clear lock rise-reset rise-clear rise-lock after-reset ticks fault up start offer nerr dv nv nd result-ready done-ready phase rv result err) :spec-override-vars () :unsigned-byte-hyps t
    :output-vars (request consume next-phase next-fault next-root next-lane) :hyp (and (equal rms-reset 1) (equal clear 0) (equal lock 1) (equal rise-reset 1) (equal rise-clear 0) (equal rise-lock 1) (equal after-reset 1) (< ticks 1999999) (equal fault 0) (equal up 0) (equal start 0) (equal offer 0) (equal nerr 0) (equal dv 0) (equal nv 0) (equal nd 0) (equal phase 6) (equal rv 1) (equal err 0) (< 0 result))
    :concl (and (equal request 0) (equal consume 1) (equal next-phase 7) (equal next-fault 0) (equal next-root result) (equal next-lane 0))))
 (make-event '(def-svtv-to-fsm-thm fqrp-retire :svtv-spec-thmname fqrp-retire-algebra
                                    :eliminate-override-vars :all :rule-classes nil))
 (make-event '(def-svtv-generalized-thm fqrp-quiet-algebra :svtv fqrp-edge :svtv-spec fqrp-spec
    :input-vars () :override-vars (phase) :spec-override-vars () :unsigned-byte-hyps t
    :output-vars (request) :hyp (not (equal phase 5))
    :concl (equal request 0)))
 (make-event '(def-svtv-to-fsm-thm fqrp-quiet :svtv-spec-thmname fqrp-quiet-algebra
                                    :eliminate-override-vars :all :rule-classes nil))
)
