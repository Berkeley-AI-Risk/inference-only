(in-package "SV")

(include-book "final-rms-gain-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-final-rms-raw-control ()
  (let ((service "u_machine.u_machine.u_token_shell.u_final_rmsnorm."))
    `(defsvtv$ fq468-final-rms-raw-control :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string service "rst_n") reset :cond reset-c :output reset-seen)
          (,(concatenate 'string service "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string service "model_lock_i") lock :cond lock-c :output lock-seen)
          (,(concatenate 'string service "state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string service "compute_cycles_q") ticks :cond ticks-c :output ticks-seen)
          (,(concatenate 'string service "range_fault_o") fault :cond fault-c :output fault-seen)
          (,(concatenate 'string service "upstream_fault_i") upstream :cond up-c :output upstream-seen)
          (,(concatenate 'string service "start_valid_i") start :cond start-c :output start-seen)
          (,(concatenate 'string service "input_valid_i") input :cond input-c :output input-seen)
          (,(concatenate 'string service "norm_fault") normfault :cond nf-c :output normfault-seen)
          (,(concatenate 'string service "sqrt_response_valid") rootvalid :cond root-c :output rootvalid-seen)
          (,(concatenate 'string service "div_response_valid") divvalid :cond div-c :output divvalid-seen)
          (,(concatenate 'string service "norm_result_valid") normvalid :cond nv-c :output normvalid-seen)
          (,(concatenate 'string service "norm_done_valid") normdone :cond nd-c :output normdone-seen)
          (,(concatenate 'string service "result_ready_i") resultready :cond rrdy-c :output resultready-seen)
          (,(concatenate 'string service "done_ready_i") doneready :cond drdy-c :output doneready-seen)
          (,(concatenate 'string service "norm_start_ready") startready :cond srdy-c :output startready-seen)
          (,(concatenate 'string service "norm_input_ready") ready :cond ready-c :output ready-seen)
          (,(concatenate 'string service "lane_index_q") lane :cond lane-c :output lane-seen)
          (,(concatenate 'string service "raw_q") raw :cond raw-c :output raw-seen)
          (,(concatenate 'string service "raw_source_exponent_q") exponent :cond exp-c :output exponent-seen))
         :outputs ((,(concatenate 'string service "norm_start_valid") child-start)
                   (,(concatenate 'string service "norm_input_valid") child-input)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides
         ((,(concatenate 'string service "rst_n") rise-reset :cond rr-c :output rise-reset-seen)
          (,(concatenate 'string service "clear_i") rise-clear :cond rc-c :output rise-clear-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string service "rst_n") after-reset :cond ar-c :output after-reset-seen))
         :outputs
         ((,(concatenate 'string service "state_q") nextphase)
          (,(concatenate 'string service "range_fault_o") nextfault)
          (,(concatenate 'string service "lane_index_q") nextlane)
          (,(concatenate 'string service "raw_q") nextraw)
          (,(concatenate 'string service "raw_source_exponent_q") nextexp)))))))

(fq468-define-final-rms-raw-control)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-final-rms-raw-control-data)
 (make-event
  '(def-svtv-refinement fq468-final-rms-raw-control fq468-final-rms-raw-control-data
     :svtv-spec fq468-final-rms-raw-control-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  `(def-svtv-generalized-thm fq468-final-rms-start-child-control-algebra
     :svtv fq468-final-rms-raw-control :svtv-spec fq468-final-rms-raw-control-spec
     :input-vars () :spec-override-vars ()
     :override-vars (ticks lane resultready doneready startready)
     :override-var-bindings ((phase 7) ,@(fq468-final-rms-gain-controls))
     :unsigned-byte-hyps t :hyp (< ticks 1999999)
     :output-vars (child-start child-input nextphase nextlane nextfault)
     :concl (and (equal child-start 1) (equal child-input 0)
                 (equal nextphase (if (equal startready 1) 8 7))
                 (equal nextlane lane) (equal nextfault 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-final-rms-opens-the-first-lane-only-on-normalizer-start
     :svtv-spec-thmname fq468-final-rms-start-child-control-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  `(def-svtv-generalized-thm fq468-final-rms-raw-retirement-control-algebra
     :svtv fq468-final-rms-raw-control :svtv-spec fq468-final-rms-raw-control-spec
     :input-vars () :spec-override-vars ()
     :override-vars (ticks lane resultready doneready ready raw exponent)
     :override-var-bindings ((phase 13) ,@(fq468-final-rms-gain-controls))
     :unsigned-byte-hyps t :hyp (< ticks 1999999)
     :output-vars (child-start child-input nextphase nextlane nextfault nextraw nextexp)
     :concl (let ((take (equal ready 1)) (last (equal lane 255)))
              (and (equal child-start 0) (equal child-input 1)
                   (equal nextphase (cond ((not take) 13) (last 14) (t 8)))
                   (equal nextlane (if (and take (not last)) (+ 1 lane) lane))
                   (equal nextfault 0) (equal nextraw raw) (equal nextexp exponent)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-final-rms-raw-offer-holds-or-retires-on-the-child-handshake
     :svtv-spec-thmname fq468-final-rms-raw-retirement-control-algebra
     :eliminate-override-vars :all :rule-classes nil)))
