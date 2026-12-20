(in-package "SV")

(include-book "rms-q-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

; Bit arithmetic for RNE. The guard bit says at least half, sticky
; distinguishes above half, and the quotient parity resolves an exact tie.
(defun fq468-rne-right (value amount)
  (if (zp amount)
      (ifix value)
    (let* ((magnitude (abs (ifix value)))
           (quotient (logtail amount magnitude))
           (guard-index (1- amount))
           (round-up (and (logbitp guard-index magnitude)
                          (or (not (equal (loghead guard-index magnitude) 0))
                              (logbitp 0 quotient))))
           (rounded (+ quotient (if round-up 1 0))))
      (if (< value 0) (- rounded) rounded))))

(defun fq468-shift-fault (value amount)
  (or (< amount -62)
      (and (< amount 0)
           (not (signed-byte-p 64 (ash value (- amount)))))))

(defun fq468-shift-word (value amount)
  (loghead 64
    (cond ((or (fq468-shift-fault value amount) (> amount 62)) 0)
          ((< amount 0) (ash value (- amount)))
          (t (fq468-rne-right value amount)))))

; Nine sampled phases cover the accepting low phase and the four rising
; edges through result publication. Each phase observes its own reset and CLEAR.
(defsvtv$ fq468-rms-shift-operation :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
  ((:label phase0 :inputs (("core_clk_i" 0))
    :overrides
    (("u_machine.u_machine.u_six_layers.u_datapath.u_rmsnorm.u_frozen_vector_normalizer.u_shift.rst_n" rst0 :cond rst0-c :output rst0-seen)
     ("u_machine.u_machine.u_six_layers.u_datapath.u_rmsnorm.u_frozen_vector_normalizer.u_shift.clear_i" clear0 :cond clear0-c :output clear0-seen)
     ("u_machine.u_machine.u_six_layers.u_datapath.u_rmsnorm.u_frozen_vector_normalizer.u_shift.request_valid_i" offer :cond offer-c :output offer-seen)
     ("u_machine.u_machine.u_six_layers.u_datapath.u_rmsnorm.u_frozen_vector_normalizer.u_shift.request_value_i[49:0]" raw :cond raw-c :output raw-seen)
     ("u_machine.u_machine.u_six_layers.u_datapath.u_rmsnorm.u_frozen_vector_normalizer.u_shift.request_shift_i" amount :cond amount-c :output amount-seen)
     ("u_machine.u_machine.u_six_layers.u_datapath.u_rmsnorm.u_frozen_vector_normalizer.u_shift.state_q" mode :cond mode-c :output mode-seen)
     ("u_machine.u_machine.u_six_layers.u_datapath.u_rmsnorm.u_frozen_vector_normalizer.u_shift.response_valid_o" old-response :cond old-response-c :output old-response-seen))
    :outputs
    (("u_machine.u_machine.u_six_layers.u_datapath.u_rmsnorm.u_frozen_vector_normalizer.u_shift.request_ready_o" ready)))
   (:label phase1 :inputs (("core_clk_i" 1))
    :overrides
    (("u_machine.u_machine.u_six_layers.u_datapath.u_rmsnorm.u_frozen_vector_normalizer.u_shift.rst_n" rst1 :cond rst1-c :output rst1-seen)
     ("u_machine.u_machine.u_six_layers.u_datapath.u_rmsnorm.u_frozen_vector_normalizer.u_shift.clear_i" clear1 :cond clear1-c :output clear1-seen)))
   (:label phase2 :inputs (("core_clk_i" 0))
    :overrides
    (("u_machine.u_machine.u_six_layers.u_datapath.u_rmsnorm.u_frozen_vector_normalizer.u_shift.rst_n" rst2 :cond rst2-c :output rst2-seen)
     ("u_machine.u_machine.u_six_layers.u_datapath.u_rmsnorm.u_frozen_vector_normalizer.u_shift.clear_i" clear2 :cond clear2-c :output clear2-seen)))
   (:label phase3 :inputs (("core_clk_i" 1))
    :overrides
    (("u_machine.u_machine.u_six_layers.u_datapath.u_rmsnorm.u_frozen_vector_normalizer.u_shift.rst_n" rst3 :cond rst3-c :output rst3-seen)
     ("u_machine.u_machine.u_six_layers.u_datapath.u_rmsnorm.u_frozen_vector_normalizer.u_shift.clear_i" clear3 :cond clear3-c :output clear3-seen)))
   (:label phase4 :inputs (("core_clk_i" 0))
    :overrides
    (("u_machine.u_machine.u_six_layers.u_datapath.u_rmsnorm.u_frozen_vector_normalizer.u_shift.rst_n" rst4 :cond rst4-c :output rst4-seen)
     ("u_machine.u_machine.u_six_layers.u_datapath.u_rmsnorm.u_frozen_vector_normalizer.u_shift.clear_i" clear4 :cond clear4-c :output clear4-seen)))
   (:label phase5 :inputs (("core_clk_i" 1))
    :overrides
    (("u_machine.u_machine.u_six_layers.u_datapath.u_rmsnorm.u_frozen_vector_normalizer.u_shift.rst_n" rst5 :cond rst5-c :output rst5-seen)
     ("u_machine.u_machine.u_six_layers.u_datapath.u_rmsnorm.u_frozen_vector_normalizer.u_shift.clear_i" clear5 :cond clear5-c :output clear5-seen)))
   (:label phase6 :inputs (("core_clk_i" 0))
    :overrides
    (("u_machine.u_machine.u_six_layers.u_datapath.u_rmsnorm.u_frozen_vector_normalizer.u_shift.rst_n" rst6 :cond rst6-c :output rst6-seen)
     ("u_machine.u_machine.u_six_layers.u_datapath.u_rmsnorm.u_frozen_vector_normalizer.u_shift.clear_i" clear6 :cond clear6-c :output clear6-seen)))
   (:label phase7 :inputs (("core_clk_i" 1))
    :overrides
    (("u_machine.u_machine.u_six_layers.u_datapath.u_rmsnorm.u_frozen_vector_normalizer.u_shift.rst_n" rst7 :cond rst7-c :output rst7-seen)
     ("u_machine.u_machine.u_six_layers.u_datapath.u_rmsnorm.u_frozen_vector_normalizer.u_shift.clear_i" clear7 :cond clear7-c :output clear7-seen)))
   (:label phase8 :inputs (("core_clk_i" 0))
    :overrides
    (("u_machine.u_machine.u_six_layers.u_datapath.u_rmsnorm.u_frozen_vector_normalizer.u_shift.rst_n" rst8 :cond rst8-c :output rst8-seen)
     ("u_machine.u_machine.u_six_layers.u_datapath.u_rmsnorm.u_frozen_vector_normalizer.u_shift.clear_i" clear8 :cond clear8-c :output clear8-seen))
    :outputs
    (("u_machine.u_machine.u_six_layers.u_datapath.u_rmsnorm.u_frozen_vector_normalizer.u_shift.response_valid_o" response)
     ("u_machine.u_machine.u_six_layers.u_datapath.u_rmsnorm.u_frozen_vector_normalizer.u_shift.response_result_o" result)
     ("u_machine.u_machine.u_six_layers.u_datapath.u_rmsnorm.u_frozen_vector_normalizer.u_shift.response_fault_o" fault)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-rms-shift-data)
 (make-event '(def-svtv-refinement fq468-rms-shift-operation fq468-rms-shift-data
              :svtv-spec fq468-rms-shift-spec :inclusive-overridekeys t
              :fsm g50-candidate-board-fsm))
 (make-event '(def-svtv-generalized-thm fq468-rms-shift-operation-algebra
     :svtv fq468-rms-shift-operation :svtv-spec fq468-rms-shift-spec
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
     :unsigned-byte-hyps t :output-vars (ready response result fault)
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
              (and (equal ready 1) (equal response 1)
                   (equal fault (if (fq468-shift-fault value shift) 1 0))
                   (equal result (fq468-shift-word value shift))))))
 (make-event '(def-svtv-to-fsm-thm fq468-g50-accepted-rms-shift-returns-rounded-word-and-fault
     :svtv-spec-thmname fq468-rms-shift-operation-algebra
     :eliminate-override-vars :all :rule-classes nil)))
