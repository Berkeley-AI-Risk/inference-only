(in-package "SV")
(include-book "q-operand-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "rms-root-math" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))
(acl2::set-rewrite-stack-limit 20000)
; State of the digit recurrence, in the original register widths.
(defun fqre-push (triple)
 (let* ((shift (nth 0 triple)) (remn (nth 1 triple)) (partial (nth 2 triple))
        (shifted (loghead 47 (logior (ash remn 2) (loghead 2 (logtail 44 shift)))))
        (trial (logior 1 (ash partial 2))) (bit (if (<= trial shifted) 1 0)))
  (list (loghead 46 (ash shift 2)) (if (equal bit 1) (- shifted trial) shifted)
        (loghead 23 (logior (ash partial 1) bit)))))
(defun fqre-run (n triple) (if (zp n) triple (fqre-run (1- n) (fqre-push triple))))
(defun fqre-state-ok (triple)
 (and (unsigned-byte-p 46 (nth 0 triple)) (unsigned-byte-p 47 (nth 1 triple)) (unsigned-byte-p 23 (nth 2 triple))))
(fgl::def-fgl-thm fqre-push-has-physical-widths
 (implies (and (unsigned-byte-p 46 shift) (unsigned-byte-p 47 remn) (unsigned-byte-p 23 partial))
          (fqre-state-ok (fqre-push (list shift remn partial)))) :rule-classes nil)

(defsvtv$ fqre-edge :design *g50-board-design* :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages ((:label low :inputs (("core_clk_i" 0))
 :overrides (("u_machine.u_machine.u_token_shell.u_final_rmsnorm.rst_n" rms-reset :cond rms-reset-test :output rms-reset-seen)
("u_machine.u_machine.u_token_shell.u_final_rmsnorm.clear_i" clear :cond clear-test :output clear-seen)
("u_machine.u_machine.u_token_shell.u_final_rmsnorm.model_lock_i" lock :cond lock-test :output lock-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.range_fault_o" fault :cond fault-test :output fault-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.sqrt_request_valid" request :cond request-test :output request-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.radicand_q" arg :cond arg-test :output arg-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.sqrt_response_ready" consume :cond consume-test :output consume-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_exact_isqrt.u_exact_board0_isqrt.busy_q" busy :cond busy-test :output busy-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_exact_isqrt.u_exact_board0_isqrt.iteration_q" iter :cond iter-test :output iter-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_exact_isqrt.u_exact_board0_isqrt.radicand_shift_q" shift :cond shift-test :output shift-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_exact_isqrt.u_exact_board0_isqrt.remainder_q" remn :cond remn-test :output remn-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_exact_isqrt.u_exact_board0_isqrt.root_q" partial :cond partial-test :output partial-seen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_exact_isqrt.u_exact_board0_isqrt.response_valid_o" rv :cond rv-test :output rv-seen))
 :outputs (("u_machine.u_machine.u_token_shell.u_final_rmsnorm.sqrt_request_ready" ready)
           ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_exact_isqrt.u_exact_board0_isqrt.rst_n" inner-reset)
           ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_exact_isqrt.u_exact_board0_isqrt.cancel_i" inner-cancel)
           ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_exact_isqrt.u_exact_board0_isqrt.request_valid_i" accepted-valid)
           ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_exact_isqrt.u_exact_board0_isqrt.request_value_i" accepted-arg)
           ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_exact_isqrt.u_exact_board0_isqrt.response_ready_i" inner-consume)))
 (:label rising :inputs (("core_clk_i" 1)) :overrides (("u_machine.u_machine.u_token_shell.u_final_rmsnorm.rst_n" rise-reset :cond rise-reset-test :output rise-reset-seen)
("u_machine.u_machine.u_token_shell.u_final_rmsnorm.clear_i" rise-clear :cond rise-clear-test :output rise-clear-seen)
("u_machine.u_machine.u_token_shell.u_final_rmsnorm.model_lock_i" rise-lock :cond rise-lock-test :output rise-lock-seen)))
 (:label after :inputs (("core_clk_i" 0)) :overrides (("u_machine.u_machine.u_token_shell.u_final_rmsnorm.rst_n" after-reset :cond after-reset-test :output after-reset-seen)) :outputs (("u_machine.u_machine.u_token_shell.u_final_rmsnorm.sqrt_response_valid" next-rv)
           ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_exact_isqrt.u_exact_board0_isqrt.response_valid_o" next-irv)
           ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.sqrt_response_result" next-result)
           ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.sqrt_response_fault" next-err)
           ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_exact_isqrt.u_exact_board0_isqrt.busy_q" next-busy)
           ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_exact_isqrt.u_exact_board0_isqrt.iteration_q" next-iter)
           ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_exact_isqrt.u_exact_board0_isqrt.radicand_shift_q" next-shift)
           ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_exact_isqrt.u_exact_board0_isqrt.remainder_q" next-rem)
           ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_exact_isqrt.u_exact_board0_isqrt.root_q" next-partial)))))
(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fqre-data)
 (make-event '(def-svtv-refinement fqre-edge fqre-data :svtv-spec fqre-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event '(def-svtv-generalized-thm fqre-idle-ready-algebra :svtv fqre-edge :svtv-spec fqre-spec
    :input-vars () :override-vars (rms-reset clear lock rise-reset rise-clear rise-lock after-reset fault busy rv) :spec-override-vars () :unsigned-byte-hyps t
    :output-vars (ready inner-cancel) :hyp (and (equal rms-reset 1) (equal clear 0) (equal lock 1) (equal rise-reset 1) (equal rise-clear 0) (equal rise-lock 1) (equal after-reset 1) (equal fault 0) (equal busy 0) (equal rv 0))
    :concl (and (equal ready 1) (equal inner-cancel 0))))
 (make-event '(def-svtv-to-fsm-thm fqre-idle-ready :svtv-spec-thmname fqre-idle-ready-algebra
                                    :eliminate-override-vars :all :rule-classes nil))
 (make-event '(def-svtv-generalized-thm fqre-take-request-algebra :svtv fqre-edge :svtv-spec fqre-spec
    :input-vars () :override-vars (rms-reset clear lock rise-reset rise-clear rise-lock after-reset fault busy rv request arg) :spec-override-vars () :unsigned-byte-hyps t
    :output-vars (next-irv next-rv next-busy next-iter next-shift next-rem next-partial next-err) :hyp (and (equal rms-reset 1) (equal clear 0) (equal lock 1) (equal rise-reset 1) (equal rise-clear 0) (equal rise-lock 1) (equal after-reset 1) (equal fault 0) (equal busy 0) (equal rv 0) (equal request 1))
    :concl (and (equal next-irv 0) (equal next-rv 0) (equal next-busy 1) (equal next-iter 0) (equal next-shift arg) (equal next-rem 0) (equal next-partial 0) (equal next-err 0))))
 (make-event '(def-svtv-to-fsm-thm fqre-take-request :svtv-spec-thmname fqre-take-request-algebra
                                    :eliminate-override-vars :all :rule-classes nil))
 (make-event '(def-svtv-generalized-thm fqre-actual-digit-algebra :svtv fqre-edge :svtv-spec fqre-spec
    :input-vars () :override-vars (rms-reset clear lock rise-reset rise-clear rise-lock after-reset fault busy rv iter shift remn partial) :spec-override-vars () :unsigned-byte-hyps t
    :output-vars (next-irv next-rv next-busy next-iter next-shift next-rem next-partial) :hyp (and (equal rms-reset 1) (equal clear 0) (equal lock 1) (equal rise-reset 1) (equal rise-clear 0) (equal rise-lock 1) (equal after-reset 1) (equal fault 0) (equal busy 1) (equal rv 0))
    :concl (let ((new (fqre-push (list shift remn partial)))) (and (equal next-shift (nth 0 new)) (equal next-rem (nth 1 new)) (equal next-partial (nth 2 new)) (if (equal iter 22) (and (equal next-busy 0) (equal next-irv 1) (equal next-rv 1)) (and (equal next-busy 1) (equal next-irv 0) (equal next-rv 0) (equal next-iter (loghead 5 (+ 1 iter)))))))))
 (make-event '(def-svtv-to-fsm-thm fqre-actual-digit :svtv-spec-thmname fqre-actual-digit-algebra
                                    :eliminate-override-vars :all :rule-classes nil))
 (make-event '(def-svtv-generalized-thm fqre-emit-last-algebra :svtv fqre-edge :svtv-spec fqre-spec
    :input-vars () :override-vars (rms-reset clear lock rise-reset rise-clear rise-lock after-reset fault busy rv iter shift remn partial) :spec-override-vars () :unsigned-byte-hyps t
    :output-vars (next-irv next-rv next-busy next-iter next-shift next-rem next-partial next-result next-err) :hyp (and (equal rms-reset 1) (equal clear 0) (equal lock 1) (equal rise-reset 1) (equal rise-clear 0) (equal rise-lock 1) (equal after-reset 1) (equal fault 0) (equal busy 1) (equal rv 0) (equal iter 22))
    :concl (let ((new (fqre-push (list shift remn partial)))) (and (equal next-shift (nth 0 new)) (equal next-rem (nth 1 new)) (equal next-partial (nth 2 new)) (if (equal iter 22) (and (equal next-busy 0) (equal next-irv 1) (equal next-rv 1) (equal next-result (nth 2 new)) (equal next-err 0)) (and (equal next-busy 1) (equal next-irv 0) (equal next-rv 0) (equal next-iter (loghead 5 (+ 1 iter)))))))))
 (make-event '(def-svtv-to-fsm-thm fqre-emit-last :svtv-spec-thmname fqre-emit-last-algebra
                                    :eliminate-override-vars :all :rule-classes nil))
 (make-event '(def-svtv-generalized-thm fqre-quiet-idle-algebra :svtv fqre-edge :svtv-spec fqre-spec
    :input-vars () :override-vars (rms-reset clear lock rise-reset rise-clear rise-lock after-reset fault busy rv request) :spec-override-vars () :unsigned-byte-hyps t
    :output-vars (next-irv next-rv next-busy) :hyp (and (equal rms-reset 1) (equal clear 0) (equal lock 1) (equal rise-reset 1) (equal rise-clear 0) (equal rise-lock 1) (equal after-reset 1) (equal fault 0) (equal busy 0) (equal rv 0) (equal request 0))
    :concl (and (equal next-busy 0) (equal next-irv 0) (equal next-rv 0))))
 (make-event '(def-svtv-to-fsm-thm fqre-quiet-idle :svtv-spec-thmname fqre-quiet-idle-algebra
                                    :eliminate-override-vars :all :rule-classes nil))
 (make-event '(def-svtv-generalized-thm fqre-consume-algebra :svtv fqre-edge :svtv-spec fqre-spec
    :input-vars () :override-vars (rms-reset clear lock rise-reset rise-clear rise-lock after-reset fault busy rv consume) :spec-override-vars () :unsigned-byte-hyps t
    :output-vars (next-irv next-rv next-busy) :hyp (and (equal rms-reset 1) (equal clear 0) (equal lock 1) (equal rise-reset 1) (equal rise-clear 0) (equal rise-lock 1) (equal after-reset 1) (equal fault 0) (equal busy 0) (equal rv 1) (equal consume 1))
    :concl (and (equal next-irv 0) (equal next-rv 0) (equal next-busy 0))))
 (make-event '(def-svtv-to-fsm-thm fqre-consume :svtv-spec-thmname fqre-consume-algebra
                                    :eliminate-override-vars :all :rule-classes nil))
)
