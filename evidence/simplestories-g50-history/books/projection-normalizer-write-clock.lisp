(in-package "SV")

(include-book "projection-normalizer-find-clock" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-projection-normalizer-write-clock ()
  (let ((path "u_machine.u_machine.u_six_layers.u_datapath.u_normalizer."))
    `(defsvtv$ fq468-projection-normalizer-write-clock :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string path "rst_n") reset :cond reset-c :output reset-seen)
          (,(concatenate 'string path "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string path "model_lock_i") lock :cond lock-c :output lock-seen)
          (,(concatenate 'string path "upstream_fault_i") upstream :cond upstream-c :output upstream-seen)
          (,(concatenate 'string path "range_fault_o") fault :cond fault-c :output fault-seen)
          (,(concatenate 'string path "start_valid_i") start :cond start-c :output start-seen)
          (,(concatenate 'string path "input_valid_i") valid :cond valid-c :output valid-seen)
          (,(concatenate 'string path "state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string path "compute_cycles_q") cycles :cond cycles-c :output cycles-seen)
          (,(concatenate 'string path "rows_q") rows :cond rows-c :output rows-seen)
          (,(concatenate 'string path "scan_index_q") scan :cond scan-c :output scan-seen)
          (,(concatenate 'string path "candidate_q") candidate :cond candidate-c :output candidate-seen)
          (,(concatenate 'string path "all_fit_q") all-fit :cond all-fit-c :output all-fit-seen)
          (,(concatenate 'string path "shift_client_q") client :cond client-c :output client-seen)
          (,(concatenate 'string path "shift_response_valid") response :cond response-c :output response-seen)
          (,(concatenate 'string path "shift_response_result") response-word :cond response-word-c :output response-word-seen)
          (,(concatenate 'string path "shift_response_fault") response-fault :cond response-fault-c :output response-fault-seen)
          (,(concatenate 'string path "result_ready_i") ready :cond ready-c :output ready-seen)
          (,(concatenate 'string path "done_ready_i") done-ready :cond done-ready-c :output done-ready-seen)
          (,(concatenate 'string path "result_row_index_o") result-row :cond result-row-c :output result-row-seen)
          (,(concatenate 'string path "result_mantissa_o") result-mantissa :cond result-mantissa-c :output result-mantissa-seen)
          (,(concatenate 'string path "result_exponent_o") result-exponent :cond result-exponent-c :output result-exponent-seen)
          (,(concatenate 'string path "result_last_o") result-last :cond result-last-c :output result-last-seen))
         :outputs ((,(concatenate 'string path "shift_response_ready") response-ready)
                   (,(concatenate 'string path "result_valid_o") result-valid)
                   (,(concatenate 'string path "done_valid_o") done-valid)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides
         ((,(concatenate 'string path "rst_n") rise-reset :cond rise-reset-c :output rise-reset-seen)
          (,(concatenate 'string path "clear_i") rise-clear :cond rise-clear-c :output rise-clear-seen)
          (,(concatenate 'string path "model_lock_i") rise-lock :cond rise-lock-c :output rise-lock-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,(concatenate 'string path "rst_n") after-reset :cond after-reset-c :output after-reset-seen))
         :outputs ((,(concatenate 'string path "state_q") next-phase)
                   (,(concatenate 'string path "rows_q") next-rows)
                   (,(concatenate 'string path "scan_index_q") next-scan)
                   (,(concatenate 'string path "candidate_q") next-candidate)
                   (,(concatenate 'string path "all_fit_q") next-all-fit)
                   (,(concatenate 'string path "range_fault_o") next-fault)
                   (,(concatenate 'string path "result_row_index_o") next-result-row)
                   (,(concatenate 'string path "result_mantissa_o") next-result-mantissa)
                   (,(concatenate 'string path "result_exponent_o") next-result-exponent)
                   (,(concatenate 'string path "result_last_o") next-result-last)))))))

(fq468-define-projection-normalizer-write-clock)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-projection-normalizer-write-clock-data)
 (make-event
  '(def-svtv-refinement fq468-projection-normalizer-write-clock fq468-projection-normalizer-write-clock-data
     :svtv-spec fq468-projection-normalizer-write-clock-spec
     :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-write-response-algebra
     :svtv fq468-projection-normalizer-write-clock :svtv-spec fq468-projection-normalizer-write-clock-spec
     :input-vars () :spec-override-vars ()
     :override-vars (cycles rows scan candidate all-fit response-word)
     :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1)
                             (clear 0) (rise-clear 0) (lock 1) (rise-lock 1)
                             (upstream 0) (fault 0) (start 0) (valid 0)
                             (phase 6) (client 1) (response 1) (response-fault 0))
     :unsigned-byte-hyps t
     :output-vars (response-ready next-phase next-rows next-scan next-candidate next-all-fit next-fault
                   next-result-row next-result-mantissa next-result-exponent next-result-last)
     :hyp (let ((word (logext 64 response-word)))
            (and (< cycles 1999999) (< 0 rows) (< scan rows)
                 (<= -32767 word) (<= word 32767)))
     :concl (and (equal response-ready 1) (equal next-phase 9) (equal next-fault 0)
                 (equal next-rows rows) (equal next-scan scan)
                 (equal next-candidate candidate) (equal next-all-fit all-fit)
                 (equal next-result-row scan)
                 (equal next-result-mantissa (loghead 16 response-word))
                 (equal next-result-exponent candidate)
                 (equal next-result-last (if (equal (+ 1 scan) rows) 1 0)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-write-response-publishes-the-rounded-result
     :svtv-spec-thmname fq468-projection-write-response-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-write-result-handshake-algebra
     :svtv fq468-projection-normalizer-write-clock :svtv-spec fq468-projection-normalizer-write-clock-spec
     :input-vars () :spec-override-vars ()
     :override-vars (cycles rows scan candidate all-fit ready result-row result-mantissa result-exponent result-last)
     :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1)
                             (clear 0) (rise-clear 0) (lock 1) (rise-lock 1)
                             (upstream 0) (fault 0) (start 0) (valid 0) (phase 9))
     :unsigned-byte-hyps t
     :output-vars (result-valid next-phase next-rows next-scan next-candidate next-all-fit next-fault
                   next-result-row next-result-mantissa next-result-exponent next-result-last)
     :hyp (and (< cycles 1999999) (< 0 rows) (< scan rows)
               (equal result-last (if (equal (+ 1 scan) rows) 1 0)))
     :concl (let ((advance (and (equal ready 1) (equal result-last 0))))
              (and (equal result-valid 1) (equal next-fault 0)
                   (equal next-phase (if (equal ready 0) 9 (if advance 7 10)))
                   (equal next-rows rows) (equal next-scan (if advance (+ 1 scan) scan))
                   (equal next-candidate candidate) (equal next-all-fit all-fit)
                   (equal next-result-row result-row)
                   (equal next-result-mantissa result-mantissa)
                   (equal next-result-exponent result-exponent)
                   (equal next-result-last result-last)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-result-holds-or-advances-on-acceptance
     :svtv-spec-thmname fq468-projection-write-result-handshake-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-write-done-handshake-algebra
     :svtv fq468-projection-normalizer-write-clock :svtv-spec fq468-projection-normalizer-write-clock-spec
     :input-vars () :spec-override-vars () :override-vars (cycles done-ready)
     :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1)
                             (clear 0) (rise-clear 0) (lock 1) (rise-lock 1)
                             (upstream 0) (fault 0) (start 0) (valid 0) (phase 10))
     :unsigned-byte-hyps t :output-vars (done-valid next-phase next-fault)
     :hyp (< cycles 1999999)
     :concl (and (equal done-valid 1) (equal next-fault 0)
                 (equal next-phase (if (equal done-ready 1) 0 10)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-done-holds-until-accepted
     :svtv-spec-thmname fq468-projection-write-done-handshake-algebra
     :eliminate-override-vars :all :rule-classes nil)))
