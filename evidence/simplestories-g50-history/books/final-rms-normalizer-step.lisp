; G50 normalizer cycle refinement derived from the earlier indexed RMS proof.
(in-package "SV")
(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "frame-normalizer-memory" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "nrm-model-shape" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun qfn-checked-solver ()
 (declare (xargs :guard t))
 (satlink::make-config :cmdline "/bin/sh ./satlink-cadical.sh" :verbose nil :mintime 0 :remove-temps t :lrat-check t))
(defattach fgl::fgl-satlink-config qfn-checked-solver)
(acl2::set-slow-alist-action nil)
(acl2::set-rewrite-stack-limit 20000)
; The SAT solver is the chain's (prod-satlink-config, attached in
; kv-staging-step.lisp): no answer of the solver is believed; with
; :lrat-check t the library reports "unsatisfiable" only after ACL2 has run
; its verified checker on the proof the solver wrote.
(defthm qfn-sat-proofs-are-checked
  (equal (satlink::config->lrat-check (qfn-checked-solver)) t)
  :rule-classes nil)
(value-triple (acl2::tshell-ensure))

; ===========================================================================
; The step run.
; ===========================================================================

(defsvtv$ qfn-step-run
 :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages ((:label current
   :inputs (("core_clk_i" 0))
   :overrides (("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.rst_n" i-reset-n :cond c-i-reset-n :output prior-i-reset-n)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.model_lock_i" lock :cond c-lock :output prior-lock)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.state_q" r-state :cond c-r-state :output prior-r-state)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.fit_length_pipe_q" r-fitlen :cond c-r-fitlen :output prior-r-fitlen)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.fit_source_pipe_q" r-fitsrc :cond c-r-fitsrc :output prior-r-fitsrc)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.fit_zero_pipe_q" r-fitzero :cond c-r-fitzero :output prior-r-fitzero)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.fit_first_pipe_q" r-fitfirst :cond c-r-fitfirst :output prior-r-fitfirst)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.layer_q" r-layer :cond c-r-layer :output prior-r-layer)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.job_q" r-job :cond c-r-job :output prior-r-job)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.rows_q" r-rows :cond c-r-rows :output prior-r-rows)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.capture_index_q" r-cap :cond c-r-cap :output prior-r-cap)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.scan_index_q" r-scan :cond c-r-scan :output prior-r-scan)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.candidate_q" r-cand :cond c-r-cand :output prior-r-cand)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.any_nonzero_q" r-anynz :cond c-r-anynz :output prior-r-anynz)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.all_fit_q" r-allfit :cond c-r-allfit :output prior-r-allfit)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.shift_client_q" r-client :cond c-r-client :output prior-r-client)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.compute_cycles_q" r-cycles :cond c-r-cycles :output prior-r-cycles)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.record_mem_q" r-mem :cond c-r-mem :output prior-r-mem)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.record_read_q" r-rd :cond c-r-rd :output prior-r-rd)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.result_row_index_o" r-ridx :cond c-r-ridx :output prior-r-ridx)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.result_mantissa_o" r-rman :cond c-r-rman :output prior-r-rman)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.result_exponent_o" r-rexp :cond c-r-rexp :output prior-r-rexp)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.result_last_o" r-rlast :cond c-r-rlast :output prior-r-rlast)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.range_fault_o" r-fault :cond c-r-fault :output prior-r-fault)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.u_shift.state_q" r-sstate :cond c-r-sstate :output prior-r-sstate)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.shift_response_valid" r-svalid :cond c-r-svalid :output prior-r-svalid)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.shift_response_result" r-sresult :cond c-r-sresult :output prior-r-sresult)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.shift_response_fault" r-sfault :cond c-r-sfault :output prior-r-sfault)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.u_shift.source_q" r-ssource :cond c-r-ssource :output prior-r-ssource)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.u_shift.low_q" r-slow :cond c-r-slow :output prior-r-slow)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.u_shift.shifted_q" r-sshifted :cond c-r-sshifted :output prior-r-sshifted)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.u_shift.amount_q" r-samount :cond c-r-samount :output prior-r-samount)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.u_shift.left_q" r-sleft :cond c-r-sleft :output prior-r-sleft)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.u_shift.negative_q" r-sneg :cond c-r-sneg :output prior-r-sneg)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.u_shift.force_zero_q" r-szero :cond c-r-szero :output prior-r-szero)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.u_shift.bad_count_q" r-sbad :cond c-r-sbad :output prior-r-sbad)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.clear_i" h-clear :cond c-h-clear :output prior-h-clear)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.start_valid_i" h-startv :cond c-h-startv :output prior-h-startv)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.fixed_layer_i" h-flayer :cond c-h-flayer :output prior-h-flayer)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.input_valid_i" h-inv :cond c-h-inv :output prior-h-inv)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.input_row_index_i" h-inidx :cond c-h-inidx :output prior-h-inidx)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.input_raw_i" h-inraw :cond c-h-inraw :output prior-h-inraw)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.input_source_exponent_i" h-inexp :cond c-h-inexp :output prior-h-inexp)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.input_last_i" h-inlast :cond c-h-inlast :output prior-h-inlast)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.result_ready_i" h-resrdy :cond c-h-resrdy :output prior-h-resrdy)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.done_ready_i" h-donerdy :cond c-h-donerdy :output prior-h-donerdy)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.upstream_fault_i" h-upfault :cond c-h-upfault :output prior-h-upfault))
   :outputs (("u_machine.u_machine.u_token_shell.u_final_rmsnorm.norm_start_ready" o-startrdy)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.norm_input_ready" o-inrdy)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.norm_result_valid" o-resv)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.norm_done_valid" o-donev)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.norm_busy" o-busy)))
  (:label rise :inputs (("core_clk_i" 1))
   :overrides (("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.rst_n" rst-rise :cond c-rst-rise :output prior-rst-rise)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.model_lock_i" lock-rise :cond c-lock-rise :output prior-lock-rise)
               ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.clear_i" clear-rise :cond c-clear-rise :output prior-clear-rise)))
  (:label next :inputs (("core_clk_i" 0))
   :overrides (("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.rst_n" rst-next :cond c-rst-next :output prior-rst-next))
   :outputs (("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.state_q" n-state)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.fit_length_pipe_q" n-fitlen)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.fit_source_pipe_q" n-fitsrc)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.fit_zero_pipe_q" n-fitzero)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.fit_first_pipe_q" n-fitfirst)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.layer_q" n-layer)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.job_q" n-job)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.rows_q" n-rows)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.capture_index_q" n-cap)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.scan_index_q" n-scan)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.candidate_q" n-cand)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.any_nonzero_q" n-anynz)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.all_fit_q" n-allfit)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.shift_client_q" n-client)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.compute_cycles_q" n-cycles)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.record_mem_q" n-mem)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.record_read_q" n-rd)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.result_row_index_o" n-ridx)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.result_mantissa_o" n-rman)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.result_exponent_o" n-rexp)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.result_last_o" n-rlast)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.range_fault_o" n-fault)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.u_shift.state_q" n-sstate)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.shift_response_valid" n-svalid)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.shift_response_result" n-sresult)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.shift_response_fault" n-sfault)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.u_shift.source_q" n-ssource)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.u_shift.low_q" n-slow)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.u_shift.shifted_q" n-sshifted)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.u_shift.amount_q" n-samount)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.u_shift.left_q" n-sleft)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.u_shift.negative_q" n-sneg)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.u_shift.force_zero_q" n-szero)
             ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.u_shift.bad_count_q" n-sbad)))))

(encapsulate nil
  (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
  (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
  (def-svtv-data-export qfn-step-run-data)
  (make-event '(def-svtv-refinement qfn-step-run qfn-step-run-data
                 :svtv-spec qfn-step-spec :inclusive-overridekeys t
                 :fsm g50-candidate-board-fsm)))
(value-triple (acl2::cw "~%QFN-REFINEMENT done~%"))

; ===========================================================================
; The facts.
; ===========================================================================
; The range invariant of the instance's indices: the memory is read and
; written inside its 682 words.
(define qfn-range-ok (r-state r-rows r-cap r-scan r-rlast)
  :verify-guards nil
  (and (< r-scan 682) (< r-cap 682)
       (or (not (equal r-state 1))
           (and (<= 1 r-rows) (<= r-rows 682) (< r-cap r-rows)))
       (or (not (member r-state '(2 3 4 5 6 7 8 9 11 12)))
           (and (<= 1 r-rows) (<= r-rows 682) (< r-scan r-rows)))
       (or (not (equal r-state 9))
           (equal r-rlast (if (equal r-scan (+ -1 r-rows)) 1 0)))))
; register 0, state_q
(define qfn-p-reg-state (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-state r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (unsigned-byte-p 4 n-state)
       (equal n-state
              (if (equal i-reset-n 1)
                 (nth 0 (acl2::nrm-control-next 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy)))
               0))))
; register 1, fit_length_pipe_q
(define qfn-p-reg-fitlen (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-fitlen r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (unsigned-byte-p 6 n-fitlen)
       (equal n-fitlen
              (if (equal i-reset-n 1)
                 (nth 1 (acl2::nrm-control-next 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy)))
               0))))
; register 2, fit_source_pipe_q
(define qfn-p-reg-fitsrc (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-fitsrc r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (unsigned-byte-p 8 n-fitsrc)
       (equal (logext 8 n-fitsrc)
              (if (equal i-reset-n 1)
                 (nth 2 (acl2::nrm-control-next 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy)))
               0))))
; register 3, fit_zero_pipe_q
(define qfn-p-reg-fitzero (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-fitzero r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (unsigned-byte-p 1 n-fitzero)
       (equal n-fitzero
              (if (equal i-reset-n 1)
                 (nth 3 (acl2::nrm-control-next 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy)))
               1))))
; register 4, fit_first_pipe_q
(define qfn-p-reg-fitfirst (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-fitfirst r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (unsigned-byte-p 8 n-fitfirst)
       (equal (logext 8 n-fitfirst)
              (if (equal i-reset-n 1)
                 (nth 4 (acl2::nrm-control-next 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy)))
               -32))))
; register 5, layer_q
(define qfn-p-reg-layer (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-layer r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (unsigned-byte-p 3 n-layer)
       (equal n-layer
              (if (equal i-reset-n 1)
                 (nth 5 (acl2::nrm-control-next 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy)))
               0))))
; register 6, job_q
(define qfn-p-reg-job (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-job r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (unsigned-byte-p 4 n-job)
       (equal n-job
              (if (equal i-reset-n 1)
                 (nth 6 (acl2::nrm-control-next 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy)))
               0))))
; register 7, rows_q
(define qfn-p-reg-rows (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-rows r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (unsigned-byte-p 10 n-rows)
       (equal n-rows
              (if (equal i-reset-n 1)
                 (nth 7 (acl2::nrm-control-next 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy)))
               0))))
; register 8, capture_index_q
(define qfn-p-reg-cap (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-cap r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (unsigned-byte-p 10 n-cap)
       (equal n-cap
              (if (equal i-reset-n 1)
                 (nth 8 (acl2::nrm-control-next 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy)))
               0))))
; register 9, scan_index_q
(define qfn-p-reg-scan (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-scan r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (unsigned-byte-p 10 n-scan)
       (equal n-scan
              (if (equal i-reset-n 1)
                 (nth 9 (acl2::nrm-control-next 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy)))
               0))))
; register 10, candidate_q
(define qfn-p-reg-cand (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-cand r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (unsigned-byte-p 8 n-cand)
       (equal (logext 8 n-cand)
              (if (equal i-reset-n 1)
                 (nth 10 (acl2::nrm-control-next 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy)))
               -32))))
; register 11, any_nonzero_q
(define qfn-p-reg-anynz (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-anynz r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (unsigned-byte-p 1 n-anynz)
       (equal n-anynz
              (if (equal i-reset-n 1)
                 (nth 11 (acl2::nrm-control-next 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy)))
               0))))
; register 12, all_fit_q
(define qfn-p-reg-allfit (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-allfit r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (unsigned-byte-p 1 n-allfit)
       (equal n-allfit
              (if (equal i-reset-n 1)
                 (nth 12 (acl2::nrm-control-next 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy)))
               1))))
; register 13, shift_client_q
(define qfn-p-reg-client (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-client r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (unsigned-byte-p 1 n-client)
       (equal n-client
              (if (equal i-reset-n 1)
                 (nth 13 (acl2::nrm-control-next 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy)))
               0))))
; register 14, compute_cycles_q
(define qfn-p-reg-cycles (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-cycles r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (unsigned-byte-p 32 n-cycles)
       (equal n-cycles
              (if (equal i-reset-n 1)
                 (nth 14 (acl2::nrm-control-next 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy)))
               0))))
; register 15, record_mem_q
(define qfn-p-reg-mem (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-mem r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (unsigned-byte-p 39556 n-mem)
       (equal n-mem
              (if (acl2::nrm-record-write 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy))
                 (nrm-slot-put-sv h-inidx h-inraw h-inexp r-mem)
               r-mem))))
; register 16, record_read_q
(define qfn-p-reg-rd (n-rd r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (unsigned-byte-p 58 n-rd)
       (equal n-rd
              (if (acl2::nrm-record-read (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad))
                 (nrm-slot-sv r-scan r-mem)
               r-rd))))
; register 17, result_row_index_o
(define qfn-p-reg-ridx (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-ridx r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (unsigned-byte-p 10 n-ridx)
       (equal n-ridx
              (if (equal i-reset-n 1)
                 (nth 15 (acl2::nrm-control-next 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy)))
               0))))
; register 18, result_mantissa_o
(define qfn-p-reg-rman (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-rman r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (unsigned-byte-p 16 n-rman)
       (equal (logext 16 n-rman)
              (if (equal i-reset-n 1)
                 (nth 16 (acl2::nrm-control-next 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy)))
               0))))
; register 19, result_exponent_o
(define qfn-p-reg-rexp (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-rexp r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (unsigned-byte-p 8 n-rexp)
       (equal (logext 8 n-rexp)
              (if (equal i-reset-n 1)
                 (nth 17 (acl2::nrm-control-next 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy)))
               0))))
; register 20, result_last_o
(define qfn-p-reg-rlast (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-rlast r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (unsigned-byte-p 1 n-rlast)
       (equal n-rlast
              (if (equal i-reset-n 1)
                 (nth 18 (acl2::nrm-control-next 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy)))
               0))))
; register 21, range_fault_o
(define qfn-p-reg-fault (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-fault r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (unsigned-byte-p 1 n-fault)
       (equal n-fault
              (if (equal i-reset-n 1)
                 (nth 19 (acl2::nrm-control-next 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy)))
               0))))
; register 22, u_shift.state_q
(define qfn-p-reg-sstate (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-sstate r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (unsigned-byte-p 3 n-sstate)
       (equal n-sstate
              (if (equal i-reset-n 1)
                 (nth 0 (acl2::nrm-shift-next 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy)))
               0))))
; register 23, shift_response_valid
(define qfn-p-reg-svalid (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-svalid r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (unsigned-byte-p 1 n-svalid)
       (equal n-svalid
              (if (equal i-reset-n 1)
                 (nth 1 (acl2::nrm-shift-next 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy)))
               0))))
; register 24, shift_response_result
(define qfn-p-reg-sresult (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-sresult r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (unsigned-byte-p 64 n-sresult)
       (equal (logext 64 n-sresult)
              (if (equal i-reset-n 1)
                 (nth 2 (acl2::nrm-shift-next 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy)))
               0))))
; register 25, shift_response_fault
(define qfn-p-reg-sfault (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-sfault r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (unsigned-byte-p 1 n-sfault)
       (equal n-sfault
              (if (equal i-reset-n 1)
                 (nth 3 (acl2::nrm-shift-next 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy)))
               0))))
; register 26, u_shift.source_q
(define qfn-p-reg-ssource (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-ssource r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (unsigned-byte-p 128 n-ssource)
       (equal n-ssource
              (nth 4 (acl2::nrm-shift-next 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy))))))
; register 27, u_shift.low_q
(define qfn-p-reg-slow (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-slow r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (unsigned-byte-p 128 n-slow)
       (equal n-slow
              (nth 5 (acl2::nrm-shift-next 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy))))))
; register 28, u_shift.shifted_q
(define qfn-p-reg-sshifted (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-sshifted r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (unsigned-byte-p 128 n-sshifted)
       (equal n-sshifted
              (nth 6 (acl2::nrm-shift-next 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy))))))
; register 29, u_shift.amount_q
(define qfn-p-reg-samount (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-samount r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (unsigned-byte-p 6 n-samount)
       (equal n-samount
              (nth 7 (acl2::nrm-shift-next 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy))))))
; register 30, u_shift.left_q
(define qfn-p-reg-sleft (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-sleft r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (unsigned-byte-p 1 n-sleft)
       (equal n-sleft
              (nth 8 (acl2::nrm-shift-next 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy))))))
; register 31, u_shift.negative_q
(define qfn-p-reg-sneg (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-sneg r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (unsigned-byte-p 1 n-sneg)
       (equal n-sneg
              (nth 9 (acl2::nrm-shift-next 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy))))))
; register 32, u_shift.force_zero_q
(define qfn-p-reg-szero (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-szero r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (unsigned-byte-p 1 n-szero)
       (equal n-szero
              (nth 10 (acl2::nrm-shift-next 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy))))))
; register 33, u_shift.bad_count_q
(define qfn-p-reg-sbad (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-sbad r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (unsigned-byte-p 1 n-sbad)
       (equal n-sbad
              (nth 11 (acl2::nrm-shift-next 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy))))))
; output start_ready_o
(define qfn-p-out-startrdy (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n o-startrdy r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (equal o-startrdy (acl2::nrm-start-ready 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy))))
; output input_ready_o
(define qfn-p-out-inrdy (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n o-inrdy r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (equal o-inrdy (acl2::nrm-input-ready 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy))))
; output result_valid_o
(define qfn-p-out-resv (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n o-resv r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (equal o-resv (acl2::nrm-result-valid 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy))))
; output done_valid_o
(define qfn-p-out-donev (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n o-donev r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (equal o-donev (acl2::nrm-done-valid 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy))))
; output busy_o
(define qfn-p-out-busy (o-busy r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (equal o-busy (acl2::nrm-busy (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad))))
; the reset, the clear and the release are two-valued
(define qfn-p-widths ()
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  t)
; the range invariant holds one cycle later
(define qfn-p-range (n-cap n-rlast n-rows n-scan n-state)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (< n-scan 682) (< n-cap 682)
       (or (not (equal n-state 1))
           (and (<= 1 n-rows) (<= n-rows 682) (< n-cap n-rows)))
       (or (not (member n-state '(2 3 4 5 6 7 8 9 11 12)))
           (and (<= 1 n-rows) (<= n-rows 682) (< n-scan n-rows)))
       (or (not (equal n-state 9))
           (equal n-rlast (if (equal n-scan (+ -1 n-rows)) 1 0)))))
(define qfn-int-o-startrdy (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-o-startrdy"
  (integerp x)))
(defthm qfn-int-o-startrdy-integerp
  (implies (qfn-int-o-startrdy x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-o-startrdy fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-o-inrdy (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-o-inrdy"
  (integerp x)))
(defthm qfn-int-o-inrdy-integerp
  (implies (qfn-int-o-inrdy x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-o-inrdy fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-o-resv (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-o-resv"
  (integerp x)))
(defthm qfn-int-o-resv-integerp
  (implies (qfn-int-o-resv x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-o-resv fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-o-donev (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-o-donev"
  (integerp x)))
(defthm qfn-int-o-donev-integerp
  (implies (qfn-int-o-donev x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-o-donev fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-o-busy (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-o-busy"
  (integerp x)))
(defthm qfn-int-o-busy-integerp
  (implies (qfn-int-o-busy x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-o-busy fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-n-state (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-n-state"
  (integerp x)))
(defthm qfn-int-n-state-integerp
  (implies (qfn-int-n-state x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-n-state fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-n-fitlen (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-n-fitlen"
  (integerp x)))
(defthm qfn-int-n-fitlen-integerp
  (implies (qfn-int-n-fitlen x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-n-fitlen fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-n-fitsrc (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-n-fitsrc"
  (integerp x)))
(defthm qfn-int-n-fitsrc-integerp
  (implies (qfn-int-n-fitsrc x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-n-fitsrc fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-n-fitzero (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-n-fitzero"
  (integerp x)))
(defthm qfn-int-n-fitzero-integerp
  (implies (qfn-int-n-fitzero x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-n-fitzero fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-n-fitfirst (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-n-fitfirst"
  (integerp x)))
(defthm qfn-int-n-fitfirst-integerp
  (implies (qfn-int-n-fitfirst x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-n-fitfirst fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-n-layer (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-n-layer"
  (integerp x)))
(defthm qfn-int-n-layer-integerp
  (implies (qfn-int-n-layer x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-n-layer fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-n-job (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-n-job"
  (integerp x)))
(defthm qfn-int-n-job-integerp
  (implies (qfn-int-n-job x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-n-job fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-n-rows (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-n-rows"
  (integerp x)))
(defthm qfn-int-n-rows-integerp
  (implies (qfn-int-n-rows x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-n-rows fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-n-cap (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-n-cap"
  (integerp x)))
(defthm qfn-int-n-cap-integerp
  (implies (qfn-int-n-cap x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-n-cap fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-n-scan (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-n-scan"
  (integerp x)))
(defthm qfn-int-n-scan-integerp
  (implies (qfn-int-n-scan x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-n-scan fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-n-cand (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-n-cand"
  (integerp x)))
(defthm qfn-int-n-cand-integerp
  (implies (qfn-int-n-cand x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-n-cand fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-n-anynz (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-n-anynz"
  (integerp x)))
(defthm qfn-int-n-anynz-integerp
  (implies (qfn-int-n-anynz x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-n-anynz fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-n-allfit (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-n-allfit"
  (integerp x)))
(defthm qfn-int-n-allfit-integerp
  (implies (qfn-int-n-allfit x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-n-allfit fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-n-client (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-n-client"
  (integerp x)))
(defthm qfn-int-n-client-integerp
  (implies (qfn-int-n-client x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-n-client fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-n-cycles (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-n-cycles"
  (integerp x)))
(defthm qfn-int-n-cycles-integerp
  (implies (qfn-int-n-cycles x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-n-cycles fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
; The record memory's next value is two-valued.  Asked directly, this is one
; SAT problem over all 39,556 bits of two differently built networks.  It is
; asked half by half instead, each half against the translation's own
; expression, and the two expressions are equal by nrm-memory-sv.lisp.
(define qfn-int-n-mem (x h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-n-mem"
  (and (4vec-p x)
       (equal (4vec->upper x)
              (if (acl2::nrm-record-write 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy))
                  (nrm-slot-put-sv h-inidx h-inraw h-inexp r-mem)
                r-mem))
       (equal (4vec->lower x)
              (if (acl2::nrm-record-write 2000000 (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad) (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy))
                  (nrm-slot-put-sv-lower h-inidx h-inraw h-inexp r-mem)
                r-mem)))))
(defthm qfn-int-n-mem-integerp
  (implies (and (qfn-int-n-mem x h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
                (unsigned-byte-p 39556 r-mem) (unsigned-byte-p 10 h-inidx)
                (unsigned-byte-p 50 h-inraw) (unsigned-byte-p 8 h-inexp)
                (qfn-range-ok r-state r-rows r-cap r-scan r-rlast))
           (integerp x))
  :hints (("Goal"
           :use ((:instance acl2::nrm-record-write-is-at-the-capture-index
                            (acl2::max 2000000)
                            (acl2::st (list r-state r-fitlen (logext 8 r-fitsrc) r-fitzero (logext 8 r-fitfirst) r-layer r-job r-rows r-cap r-scan (logext 8 r-cand) r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx (logext 16 r-rman) (logext 8 r-rexp) r-rlast r-fault r-sstate r-svalid (logext 64 r-sresult) r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad))
                            (acl2::in (list i-reset-n h-clear 1 h-upfault h-startv h-flayer 0 h-inv h-inidx (logext 50 h-inraw) (logext 8 h-inexp) h-inlast h-resrdy h-donerdy)))
                 (:instance nrm-4vec-with-equal-halves-is-an-integer (m (4vec->upper x))))
           :in-theory (e/d (qfn-int-n-mem fgl::fgl-prove-fn qfn-range-ok)
                           (acl2::nrm-record-write logext))))
  :rule-classes ((:forward-chaining :trigger-terms ((qfn-int-n-mem x h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))))
(define qfn-int-n-rd (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-n-rd"
  (integerp x)))
(defthm qfn-int-n-rd-integerp
  (implies (qfn-int-n-rd x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-n-rd fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-n-ridx (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-n-ridx"
  (integerp x)))
(defthm qfn-int-n-ridx-integerp
  (implies (qfn-int-n-ridx x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-n-ridx fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-n-rman (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-n-rman"
  (integerp x)))
(defthm qfn-int-n-rman-integerp
  (implies (qfn-int-n-rman x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-n-rman fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-n-rexp (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-n-rexp"
  (integerp x)))
(defthm qfn-int-n-rexp-integerp
  (implies (qfn-int-n-rexp x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-n-rexp fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-n-rlast (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-n-rlast"
  (integerp x)))
(defthm qfn-int-n-rlast-integerp
  (implies (qfn-int-n-rlast x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-n-rlast fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-n-fault (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-n-fault"
  (integerp x)))
(defthm qfn-int-n-fault-integerp
  (implies (qfn-int-n-fault x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-n-fault fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-n-sstate (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-n-sstate"
  (integerp x)))
(defthm qfn-int-n-sstate-integerp
  (implies (qfn-int-n-sstate x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-n-sstate fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-n-svalid (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-n-svalid"
  (integerp x)))
(defthm qfn-int-n-svalid-integerp
  (implies (qfn-int-n-svalid x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-n-svalid fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-n-sresult (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-n-sresult"
  (integerp x)))
(defthm qfn-int-n-sresult-integerp
  (implies (qfn-int-n-sresult x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-n-sresult fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-n-sfault (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-n-sfault"
  (integerp x)))
(defthm qfn-int-n-sfault-integerp
  (implies (qfn-int-n-sfault x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-n-sfault fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-n-ssource (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-n-ssource"
  (integerp x)))
(defthm qfn-int-n-ssource-integerp
  (implies (qfn-int-n-ssource x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-n-ssource fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-n-slow (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-n-slow"
  (integerp x)))
(defthm qfn-int-n-slow-integerp
  (implies (qfn-int-n-slow x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-n-slow fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-n-sshifted (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-n-sshifted"
  (integerp x)))
(defthm qfn-int-n-sshifted-integerp
  (implies (qfn-int-n-sshifted x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-n-sshifted fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-n-samount (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-n-samount"
  (integerp x)))
(defthm qfn-int-n-samount-integerp
  (implies (qfn-int-n-samount x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-n-samount fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-n-sleft (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-n-sleft"
  (integerp x)))
(defthm qfn-int-n-sleft-integerp
  (implies (qfn-int-n-sleft x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-n-sleft fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-n-sneg (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-n-sneg"
  (integerp x)))
(defthm qfn-int-n-sneg-integerp
  (implies (qfn-int-n-sneg x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-n-sneg fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-n-szero (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-n-szero"
  (integerp x)))
(defthm qfn-int-n-szero-integerp
  (implies (qfn-int-n-szero x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-n-szero fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(define qfn-int-n-sbad (x) :verify-guards nil
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-int-n-sbad"
  (integerp x)))
(defthm qfn-int-n-sbad-integerp
  (implies (qfn-int-n-sbad x) (integerp x))
  :hints (("Goal" :in-theory (enable qfn-int-n-sbad fgl::fgl-prove-fn)))
  :rule-classes :forward-chaining)
(in-theory (disable qfn-int-o-startrdy qfn-int-o-inrdy qfn-int-o-resv qfn-int-o-donev qfn-int-o-busy qfn-int-n-state qfn-int-n-fitlen qfn-int-n-fitsrc qfn-int-n-fitzero qfn-int-n-fitfirst qfn-int-n-layer qfn-int-n-job qfn-int-n-rows qfn-int-n-cap qfn-int-n-scan qfn-int-n-cand qfn-int-n-anynz qfn-int-n-allfit qfn-int-n-client qfn-int-n-cycles qfn-int-n-mem qfn-int-n-rd qfn-int-n-ridx qfn-int-n-rman qfn-int-n-rexp qfn-int-n-rlast qfn-int-n-fault qfn-int-n-sstate qfn-int-n-svalid qfn-int-n-sresult qfn-int-n-sfault qfn-int-n-ssource qfn-int-n-slow qfn-int-n-sshifted qfn-int-n-samount qfn-int-n-sleft qfn-int-n-sneg qfn-int-n-szero qfn-int-n-sbad))

(define qfn-fact-reg-state (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-state r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-reg-state"
  (qfn-p-reg-state h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper n-state) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-reg-fitlen (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-fitlen r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-reg-fitlen"
  (qfn-p-reg-fitlen h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper n-fitlen) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-reg-fitsrc (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-fitsrc r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-reg-fitsrc"
  (qfn-p-reg-fitsrc h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper n-fitsrc) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-reg-fitzero (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-fitzero r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-reg-fitzero"
  (qfn-p-reg-fitzero h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper n-fitzero) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-reg-fitfirst (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-fitfirst r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-reg-fitfirst"
  (qfn-p-reg-fitfirst h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper n-fitfirst) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-reg-layer (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-layer r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-reg-layer"
  (qfn-p-reg-layer h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper n-layer) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-reg-job (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-job r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-reg-job"
  (qfn-p-reg-job h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper n-job) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-reg-rows (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-rows r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-reg-rows"
  (qfn-p-reg-rows h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper n-rows) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-reg-cap (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-cap r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-reg-cap"
  (qfn-p-reg-cap h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper n-cap) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-reg-scan (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-scan r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-reg-scan"
  (qfn-p-reg-scan h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper n-scan) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-reg-cand (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-cand r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-reg-cand"
  (qfn-p-reg-cand h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper n-cand) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-reg-anynz (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-anynz r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-reg-anynz"
  (qfn-p-reg-anynz h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper n-anynz) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-reg-allfit (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-allfit r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-reg-allfit"
  (qfn-p-reg-allfit h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper n-allfit) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-reg-client (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-client r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-reg-client"
  (qfn-p-reg-client h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper n-client) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-reg-cycles (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-cycles r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-reg-cycles"
  (qfn-p-reg-cycles h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper n-cycles) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-reg-mem (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-mem r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-reg-mem"
  (qfn-p-reg-mem h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper n-mem) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-reg-rd (n-rd r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-reg-rd"
  (qfn-p-reg-rd (4vec->upper n-rd) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-reg-ridx (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-ridx r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-reg-ridx"
  (qfn-p-reg-ridx h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper n-ridx) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-reg-rman (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-rman r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-reg-rman"
  (qfn-p-reg-rman h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper n-rman) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-reg-rexp (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-rexp r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-reg-rexp"
  (qfn-p-reg-rexp h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper n-rexp) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-reg-rlast (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-rlast r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-reg-rlast"
  (qfn-p-reg-rlast h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper n-rlast) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-reg-fault (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-fault r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-reg-fault"
  (qfn-p-reg-fault h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper n-fault) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-reg-sstate (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-sstate r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-reg-sstate"
  (qfn-p-reg-sstate h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper n-sstate) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-reg-svalid (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-svalid r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-reg-svalid"
  (qfn-p-reg-svalid h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper n-svalid) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-reg-sresult (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-sresult r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-reg-sresult"
  (qfn-p-reg-sresult h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper n-sresult) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-reg-sfault (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-sfault r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-reg-sfault"
  (qfn-p-reg-sfault h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper n-sfault) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-reg-ssource (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-ssource r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-reg-ssource"
  (qfn-p-reg-ssource h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper n-ssource) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-reg-slow (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-slow r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-reg-slow"
  (qfn-p-reg-slow h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper n-slow) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-reg-sshifted (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-sshifted r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-reg-sshifted"
  (qfn-p-reg-sshifted h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper n-sshifted) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-reg-samount (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-samount r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-reg-samount"
  (qfn-p-reg-samount h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper n-samount) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-reg-sleft (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-sleft r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-reg-sleft"
  (qfn-p-reg-sleft h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper n-sleft) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-reg-sneg (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-sneg r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-reg-sneg"
  (qfn-p-reg-sneg h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper n-sneg) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-reg-szero (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-szero r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-reg-szero"
  (qfn-p-reg-szero h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper n-szero) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-reg-sbad (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-sbad r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-reg-sbad"
  (qfn-p-reg-sbad h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper n-sbad) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-out-startrdy (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n o-startrdy r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-out-startrdy"
  (qfn-p-out-startrdy h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper o-startrdy) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-out-inrdy (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n o-inrdy r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-out-inrdy"
  (qfn-p-out-inrdy h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper o-inrdy) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-out-resv (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n o-resv r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-out-resv"
  (qfn-p-out-resv h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper o-resv) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-out-donev (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n o-donev r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-out-donev"
  (qfn-p-out-donev h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n (4vec->upper o-donev) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-out-busy (o-busy r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-out-busy"
  (qfn-p-out-busy (4vec->upper o-busy) r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)))
(define qfn-fact-widths ()
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-widths"
  (qfn-p-widths )))
(define qfn-fact-range (n-cap n-rlast n-rows n-scan n-state)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (fgl::fgl-prove (fgl::make-fgl-satlink-monolithic-sat-config) "qfn-fact-range"
  (qfn-p-range (4vec->upper n-cap) (4vec->upper n-rlast) (4vec->upper n-rows) (4vec->upper n-scan) (4vec->upper n-state))))
(in-theory (disable qfn-fact-reg-state qfn-fact-reg-fitlen qfn-fact-reg-fitsrc qfn-fact-reg-fitzero qfn-fact-reg-fitfirst qfn-fact-reg-layer qfn-fact-reg-job qfn-fact-reg-rows qfn-fact-reg-cap qfn-fact-reg-scan qfn-fact-reg-cand qfn-fact-reg-anynz qfn-fact-reg-allfit qfn-fact-reg-client qfn-fact-reg-cycles qfn-fact-reg-mem qfn-fact-reg-rd qfn-fact-reg-ridx qfn-fact-reg-rman qfn-fact-reg-rexp qfn-fact-reg-rlast qfn-fact-reg-fault qfn-fact-reg-sstate qfn-fact-reg-svalid qfn-fact-reg-sresult qfn-fact-reg-sfault qfn-fact-reg-ssource qfn-fact-reg-slow qfn-fact-reg-sshifted qfn-fact-reg-samount qfn-fact-reg-sleft qfn-fact-reg-sneg qfn-fact-reg-szero qfn-fact-reg-sbad qfn-fact-out-startrdy qfn-fact-out-inrdy qfn-fact-out-resv qfn-fact-out-donev qfn-fact-out-busy qfn-fact-widths qfn-fact-range))
(define qfn-step-concl (h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-allfit n-anynz n-cand n-cap n-client n-cycles n-fault n-fitfirst n-fitlen n-fitsrc n-fitzero n-job n-layer n-mem n-rd n-rexp n-ridx n-rlast n-rman n-rows n-samount n-sbad n-scan n-sfault n-sleft n-slow n-sneg n-sresult n-sshifted n-ssource n-sstate n-state n-svalid n-szero o-busy o-donev o-inrdy o-resv o-startrdy r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
  :verify-guards nil :ignore-ok t :irrelevant-formals-ok t
  (and (qfn-fact-reg-state h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-state r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-reg-fitlen h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-fitlen r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-reg-fitsrc h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-fitsrc r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-reg-fitzero h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-fitzero r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-reg-fitfirst h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-fitfirst r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-reg-layer h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-layer r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-reg-job h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-job r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-reg-rows h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-rows r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-reg-cap h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-cap r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-reg-scan h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-scan r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-reg-cand h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-cand r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-reg-anynz h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-anynz r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-reg-allfit h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-allfit r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-reg-client h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-client r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-reg-cycles h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-cycles r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-reg-mem h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-mem r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-reg-rd n-rd r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-reg-ridx h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-ridx r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-reg-rman h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-rman r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-reg-rexp h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-rexp r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-reg-rlast h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-rlast r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-reg-fault h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-fault r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-reg-sstate h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-sstate r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-reg-svalid h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-svalid r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-reg-sresult h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-sresult r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-reg-sfault h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-sfault r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-reg-ssource h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-ssource r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-reg-slow h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-slow r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-reg-sshifted h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-sshifted r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-reg-samount h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-samount r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-reg-sleft h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-sleft r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-reg-sneg h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-sneg r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-reg-szero h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-szero r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-reg-sbad h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-sbad r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-out-startrdy h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n o-startrdy r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-out-inrdy h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n o-inrdy r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-out-resv h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n o-resv r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-out-donev h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n o-donev r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-out-busy o-busy r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
       (qfn-fact-widths )
       (qfn-fact-range n-cap n-rlast n-rows n-scan n-state)))
(in-theory (disable qfn-step-concl))
(encapsulate nil
  (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
  (make-event
   '(def-svtv-generalized-thm qfn-step-svtv-thm
     :svtv qfn-step-run
     :svtv-spec qfn-step-spec
     :input-vars :all
     :output-vars (o-startrdy o-inrdy o-resv o-donev o-busy n-state n-fitlen n-fitsrc n-fitzero n-fitfirst n-layer n-job n-rows n-cap n-scan n-cand n-anynz n-allfit n-client n-cycles n-mem n-rd n-ridx n-rman n-rexp n-rlast n-fault n-sstate n-svalid n-sresult n-sfault n-ssource n-slow n-sshifted n-samount n-sleft n-sneg n-szero n-sbad)
     :unsigned-byte-hyps t
     :no-integerp t
     :enable (qfn-int-o-startrdy-integerp qfn-int-o-inrdy-integerp qfn-int-o-resv-integerp qfn-int-o-donev-integerp qfn-int-o-busy-integerp qfn-int-n-state-integerp qfn-int-n-fitlen-integerp qfn-int-n-fitsrc-integerp qfn-int-n-fitzero-integerp qfn-int-n-fitfirst-integerp qfn-int-n-layer-integerp qfn-int-n-job-integerp qfn-int-n-rows-integerp qfn-int-n-cap-integerp qfn-int-n-scan-integerp qfn-int-n-cand-integerp qfn-int-n-anynz-integerp qfn-int-n-allfit-integerp qfn-int-n-client-integerp qfn-int-n-cycles-integerp qfn-int-n-mem-integerp qfn-int-n-rd-integerp qfn-int-n-ridx-integerp qfn-int-n-rman-integerp qfn-int-n-rexp-integerp qfn-int-n-rlast-integerp qfn-int-n-fault-integerp qfn-int-n-sstate-integerp qfn-int-n-svalid-integerp qfn-int-n-sresult-integerp qfn-int-n-sfault-integerp qfn-int-n-ssource-integerp qfn-int-n-slow-integerp qfn-int-n-sshifted-integerp qfn-int-n-samount-integerp qfn-int-n-sleft-integerp qfn-int-n-sneg-integerp qfn-int-n-szero-integerp qfn-int-n-sbad-integerp)
     :override-vars (i-reset-n rst-rise rst-next lock lock-rise clear-rise r-state r-fitlen r-fitsrc r-fitzero r-fitfirst r-layer r-job r-rows r-cap r-scan r-cand r-anynz r-allfit r-client r-cycles r-mem r-rd r-ridx r-rman r-rexp r-rlast r-fault r-sstate r-svalid r-sresult r-sfault r-ssource r-slow r-sshifted r-samount r-sleft r-sneg r-szero r-sbad h-clear h-startv h-flayer h-inv h-inidx h-inraw h-inexp h-inlast h-resrdy h-donerdy h-upfault)
     :spec-override-vars ()
     :hyp (and (equal lock 1) (equal lock-rise 1) (equal rst-rise i-reset-n) (equal rst-next i-reset-n) (equal clear-rise h-clear) (qfn-range-ok r-state r-rows r-cap r-scan r-rlast))
     :concl (and (qfn-int-o-startrdy o-startrdy)
          (qfn-int-o-inrdy o-inrdy)
          (qfn-int-o-resv o-resv)
          (qfn-int-o-donev o-donev)
          (qfn-int-o-busy o-busy)
          (qfn-int-n-state n-state)
          (qfn-int-n-fitlen n-fitlen)
          (qfn-int-n-fitsrc n-fitsrc)
          (qfn-int-n-fitzero n-fitzero)
          (qfn-int-n-fitfirst n-fitfirst)
          (qfn-int-n-layer n-layer)
          (qfn-int-n-job n-job)
          (qfn-int-n-rows n-rows)
          (qfn-int-n-cap n-cap)
          (qfn-int-n-scan n-scan)
          (qfn-int-n-cand n-cand)
          (qfn-int-n-anynz n-anynz)
          (qfn-int-n-allfit n-allfit)
          (qfn-int-n-client n-client)
          (qfn-int-n-cycles n-cycles)
          (qfn-int-n-mem n-mem h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero)
          (qfn-int-n-rd n-rd)
          (qfn-int-n-ridx n-ridx)
          (qfn-int-n-rman n-rman)
          (qfn-int-n-rexp n-rexp)
          (qfn-int-n-rlast n-rlast)
          (qfn-int-n-fault n-fault)
          (qfn-int-n-sstate n-sstate)
          (qfn-int-n-svalid n-svalid)
          (qfn-int-n-sresult n-sresult)
          (qfn-int-n-sfault n-sfault)
          (qfn-int-n-ssource n-ssource)
          (qfn-int-n-slow n-slow)
          (qfn-int-n-sshifted n-sshifted)
          (qfn-int-n-samount n-samount)
          (qfn-int-n-sleft n-sleft)
          (qfn-int-n-sneg n-sneg)
          (qfn-int-n-szero n-szero)
          (qfn-int-n-sbad n-sbad)
          (qfn-step-concl h-clear h-donerdy h-flayer h-inexp h-inidx h-inlast h-inraw h-inv h-resrdy h-startv h-upfault i-reset-n n-allfit n-anynz n-cand n-cap n-client n-cycles n-fault n-fitfirst n-fitlen n-fitsrc n-fitzero n-job n-layer n-mem n-rd n-rexp n-ridx n-rlast n-rman n-rows n-samount n-sbad n-scan n-sfault n-sleft n-slow n-sneg n-sresult n-sshifted n-ssource n-sstate n-state n-svalid n-szero o-busy o-donev o-inrdy o-resv o-startrdy r-allfit r-anynz r-cand r-cap r-client r-cycles r-fault r-fitfirst r-fitlen r-fitsrc r-fitzero r-job r-layer r-mem r-rd r-rexp r-ridx r-rlast r-rman r-rows r-samount r-sbad r-scan r-sfault r-sleft r-slow r-sneg r-sresult r-sshifted r-ssource r-sstate r-state r-svalid r-szero))))
  (value-triple (acl2::cw "~%QFN-STEP-LEMMA proved~%")))
