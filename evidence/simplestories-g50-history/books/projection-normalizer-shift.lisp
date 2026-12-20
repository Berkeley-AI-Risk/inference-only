(in-package "SV")

(include-book "rms-shift-model"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

; Nine sampled phases cover the accepting low phase and the four rising
; edges through result publication. Each phase observes its own reset and CLEAR.
(defsvtv$ fq468-projection-normalizer-shift-operation :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
  ((:label phase0 :inputs (("core_clk_i" 0))
    :overrides
    (("u_machine.u_machine.u_six_layers.u_datapath.u_normalizer.u_shift.rst_n" rst0 :cond rst0-c :output rst0-seen)
     ("u_machine.u_machine.u_six_layers.u_datapath.u_normalizer.u_shift.clear_i" clear0 :cond clear0-c :output clear0-seen)
     ("u_machine.u_machine.u_six_layers.u_datapath.u_normalizer.u_shift.request_valid_i" offer :cond offer-c :output offer-seen)
     ("u_machine.u_machine.u_six_layers.u_datapath.u_normalizer.u_shift.request_value_i[49:0]" raw :cond raw-c :output raw-seen)
     ("u_machine.u_machine.u_six_layers.u_datapath.u_normalizer.u_shift.request_shift_i" amount :cond amount-c :output amount-seen)
     ("u_machine.u_machine.u_six_layers.u_datapath.u_normalizer.u_shift.state_q" mode :cond mode-c :output mode-seen)
     ("u_machine.u_machine.u_six_layers.u_datapath.u_normalizer.u_shift.response_valid_o" old-response :cond old-response-c :output old-response-seen))
    :outputs
    (("u_machine.u_machine.u_six_layers.u_datapath.u_normalizer.u_shift.request_ready_o" ready)))
   (:label phase1 :inputs (("core_clk_i" 1))
    :overrides
    (("u_machine.u_machine.u_six_layers.u_datapath.u_normalizer.u_shift.rst_n" rst1 :cond rst1-c :output rst1-seen)
     ("u_machine.u_machine.u_six_layers.u_datapath.u_normalizer.u_shift.clear_i" clear1 :cond clear1-c :output clear1-seen)))
   (:label phase2 :inputs (("core_clk_i" 0))
    :overrides
    (("u_machine.u_machine.u_six_layers.u_datapath.u_normalizer.u_shift.rst_n" rst2 :cond rst2-c :output rst2-seen)
     ("u_machine.u_machine.u_six_layers.u_datapath.u_normalizer.u_shift.clear_i" clear2 :cond clear2-c :output clear2-seen))
    :outputs (("u_machine.u_machine.u_six_layers.u_datapath.u_normalizer.u_shift.response_valid_o" response2)))
   (:label phase3 :inputs (("core_clk_i" 1))
    :overrides
    (("u_machine.u_machine.u_six_layers.u_datapath.u_normalizer.u_shift.rst_n" rst3 :cond rst3-c :output rst3-seen)
     ("u_machine.u_machine.u_six_layers.u_datapath.u_normalizer.u_shift.clear_i" clear3 :cond clear3-c :output clear3-seen)))
   (:label phase4 :inputs (("core_clk_i" 0))
    :overrides
    (("u_machine.u_machine.u_six_layers.u_datapath.u_normalizer.u_shift.rst_n" rst4 :cond rst4-c :output rst4-seen)
     ("u_machine.u_machine.u_six_layers.u_datapath.u_normalizer.u_shift.clear_i" clear4 :cond clear4-c :output clear4-seen))
    :outputs (("u_machine.u_machine.u_six_layers.u_datapath.u_normalizer.u_shift.response_valid_o" response4)))
   (:label phase5 :inputs (("core_clk_i" 1))
    :overrides
    (("u_machine.u_machine.u_six_layers.u_datapath.u_normalizer.u_shift.rst_n" rst5 :cond rst5-c :output rst5-seen)
     ("u_machine.u_machine.u_six_layers.u_datapath.u_normalizer.u_shift.clear_i" clear5 :cond clear5-c :output clear5-seen)))
   (:label phase6 :inputs (("core_clk_i" 0))
    :overrides
    (("u_machine.u_machine.u_six_layers.u_datapath.u_normalizer.u_shift.rst_n" rst6 :cond rst6-c :output rst6-seen)
     ("u_machine.u_machine.u_six_layers.u_datapath.u_normalizer.u_shift.clear_i" clear6 :cond clear6-c :output clear6-seen))
    :outputs (("u_machine.u_machine.u_six_layers.u_datapath.u_normalizer.u_shift.response_valid_o" response6)))
   (:label phase7 :inputs (("core_clk_i" 1))
    :overrides
    (("u_machine.u_machine.u_six_layers.u_datapath.u_normalizer.u_shift.rst_n" rst7 :cond rst7-c :output rst7-seen)
     ("u_machine.u_machine.u_six_layers.u_datapath.u_normalizer.u_shift.clear_i" clear7 :cond clear7-c :output clear7-seen)))
   (:label phase8 :inputs (("core_clk_i" 0))
    :overrides
    (("u_machine.u_machine.u_six_layers.u_datapath.u_normalizer.u_shift.rst_n" rst8 :cond rst8-c :output rst8-seen)
     ("u_machine.u_machine.u_six_layers.u_datapath.u_normalizer.u_shift.clear_i" clear8 :cond clear8-c :output clear8-seen))
    :outputs
    (("u_machine.u_machine.u_six_layers.u_datapath.u_normalizer.u_shift.response_valid_o" response)
     ("u_machine.u_machine.u_six_layers.u_datapath.u_normalizer.u_shift.state_q" response-mode)
     ("u_machine.u_machine.u_six_layers.u_datapath.u_normalizer.u_shift.response_result_o" result)
     ("u_machine.u_machine.u_six_layers.u_datapath.u_normalizer.u_shift.response_fault_o" fault)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-projection-normalizer-shift-data)
 (make-event '(def-svtv-refinement fq468-projection-normalizer-shift-operation fq468-projection-normalizer-shift-data
              :svtv-spec fq468-projection-normalizer-shift-spec :inclusive-overridekeys t
              :fsm g50-candidate-board-fsm))
 (make-event '(def-svtv-generalized-thm fq468-projection-normalizer-shift-operation-algebra
     :svtv fq468-projection-normalizer-shift-operation :svtv-spec fq468-projection-normalizer-shift-spec
     :input-vars () :spec-override-vars ()
     :override-vars (offer raw amount mode old-response
                     rst0 clear0
                     rst1 clear1
                     rst2 clear2
                     rst3 clear3
                     rst4 clear4
                     rst5 clear5
                     rst6 clear6
                     rst7 clear7
                     rst8 clear8)
     :unsigned-byte-hyps t :output-vars (ready response2 response4 response6 response response-mode result fault)
     :enable (fq468-shift-fault fq468-shift-word fq468-rne-right)
     :hyp (and (equal offer 1) (equal mode 0) (equal old-response 0)
                (equal rst0 1) (equal clear0 0)
                (equal rst1 1) (equal clear1 0)
                (equal rst2 1) (equal clear2 0)
                (equal rst3 1) (equal clear3 0)
                (equal rst4 1) (equal clear4 0)
                (equal rst5 1) (equal clear5 0)
                (equal rst6 1) (equal clear6 0)
                (equal rst7 1) (equal clear7 0)
                (equal rst8 1) (equal clear8 0))
     :concl (let ((value (logext 50 raw)) (shift (logext 9 amount)))
              (and (equal ready 1) (equal response 1) (equal response-mode 5)
                   (equal response2 0) (equal response4 0) (equal response6 0)
                   (equal fault (if (fq468-shift-fault value shift) 1 0))
                   (equal result (fq468-shift-word value shift))))))
 (make-event '(def-svtv-to-fsm-thm fq468-g50-accepted-projection-shift-returns-rounded-word-and-fault
     :svtv-spec-thmname fq468-projection-normalizer-shift-operation-algebra
     :eliminate-override-vars :all :rule-classes nil)))
