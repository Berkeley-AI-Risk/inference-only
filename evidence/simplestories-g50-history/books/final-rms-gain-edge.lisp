(in-package "SV")

(include-book "final-rms-raw-ingress"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

; The guarded instance first registers the signed unit times gamma, then
; registers the scaled raw product and its source exponent.
(defsvtv$ fq468-final-rms-gain-edge :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_machine.u_token_shell.u_final_rmsnorm.state_q" phase :cond phase-test :output phase-seen)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.compute_cycles_q" ticks :cond ticks-test :output ticks-seen)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.range_fault_o" fault :cond fault-test :output fault-seen)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.upstream_fault_i" upstream :cond upstream-test :output upstream-seen)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.start_valid_i" start :cond start-test :output start-seen)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.input_valid_i" input :cond input-test :output input-seen)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.norm_fault" normfault :cond normfault-test :output normfault-seen)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.sqrt_response_valid" rootvalid :cond rootvalid-test :output rootvalid-seen)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.div_response_valid" divvalid :cond divvalid-test :output divvalid-seen)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.norm_result_valid" normvalid :cond normvalid-test :output normvalid-seen)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.norm_done_valid" normdone :cond normdone-test :output normdone-seen)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.result_ready_i" resultready :cond resultready-test :output resultready-seen)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.done_ready_i" doneready :cond doneready-test :output doneready-seen)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.lane_index_q" lane :cond lane-test :output lane-seen)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.rms_normalized_q" unit :cond unit-test :output unit-seen)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.rom_coefficient" coefficient :cond coefficient-test :output coefficient-seen)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.weight_product_q" weight :cond weight-test :output weight-seen)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.rom_multiplier" multiplier :cond multiplier-test :output multiplier-seen)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.rom_tensor_exponent" gammaexp :cond gammaexp-test :output gammaexp-seen)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.rst_n" reset :cond reset-test :output reset-seen)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.clear_i" clear :cond clear-test :output clear-seen)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.model_lock_i" lock :cond lock-test :output lock-seen)))
  (:label rise :inputs (("core_clk_i" 1))
   :overrides
   (("u_machine.u_machine.u_token_shell.u_final_rmsnorm.rst_n" rise-reset :cond rise-reset-test :output rise-reset-seen)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.clear_i" rise-clear :cond rise-clear-test :output rise-clear-seen)))
  (:label after :inputs (("core_clk_i" 0))
   :overrides (("u_machine.u_machine.u_token_shell.u_final_rmsnorm.rst_n" after-reset :cond after-reset-test :output after-reset-seen))
   :outputs
   (("u_machine.u_machine.u_token_shell.u_final_rmsnorm.state_q" nextphase)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.range_fault_o" nextfault)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.lane_index_q" nextlane)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.weight_product_q" nextweight)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.raw_q" nextraw)
    ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.raw_source_exponent_q" nextexp)))))

(defun fq468-final-rms-gain-controls ()
  '((reset 1) (rise-reset 1) (after-reset 1) (clear 0) (rise-clear 0) (lock 1)
    (fault 0) (upstream 0) (start 0) (input 0) (normfault 0)
    (rootvalid 0) (divvalid 0) (normvalid 0) (normdone 0)))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-final-rms-gain-edge-data)
 (make-event '(def-svtv-refinement fq468-final-rms-gain-edge fq468-final-rms-gain-edge-data
              :svtv-spec fq468-final-rms-gain-edge-spec :inclusive-overridekeys t
              :fsm g50-candidate-board-fsm))
 (make-event
  `(def-svtv-generalized-thm fq468-final-rms-gamma-product-algebra
     :svtv fq468-final-rms-gain-edge :svtv-spec fq468-final-rms-gain-edge-spec
     :input-vars () :spec-override-vars ()
     :override-vars (ticks lane unit coefficient resultready doneready)
     :override-var-bindings ((phase 11) ,@(fq468-final-rms-gain-controls))
     :output-vars (nextphase nextlane nextfault nextweight)
     :unsigned-byte-hyps t
     :hyp (< ticks 1999999)
     :concl (and (equal nextphase 12) (equal nextlane lane) (equal nextfault 0)
                 (equal nextweight (loghead 26 (* (logext 10 coefficient) (logext 16 unit)))))))
 (make-event '(def-svtv-to-fsm-thm fq468-g50-final-rms-registers-the-gamma-product
     :svtv-spec-thmname fq468-final-rms-gamma-product-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  `(def-svtv-generalized-thm fq468-final-rms-scale-product-algebra
     :svtv fq468-final-rms-gain-edge :svtv-spec fq468-final-rms-gain-edge-spec
     :input-vars () :spec-override-vars ()
     :override-vars (ticks lane weight resultready doneready)
     :override-var-bindings ((phase 12) (multiplier 23930) (gammaexp 249)
                             ,@(fq468-final-rms-gain-controls))
     :output-vars (nextphase nextlane nextfault nextraw nextexp)
     :unsigned-byte-hyps t
     :hyp (and (< ticks 1999999)
               (<= -16777216 (logext 26 weight))
               (<= (logext 26 weight) 16777216))
     :concl (and (equal nextphase 13) (equal nextlane lane) (equal nextfault 0)
                 (equal nextraw (loghead 50 (* (logext 26 weight) 23930)))
                 (equal nextexp 222))))
 (make-event '(def-svtv-to-fsm-thm fq468-g50-final-rms-registers-the-detached-scaled-product
     :svtv-spec-thmname fq468-final-rms-scale-product-algebra
     :eliminate-override-vars :all :rule-classes nil)))
