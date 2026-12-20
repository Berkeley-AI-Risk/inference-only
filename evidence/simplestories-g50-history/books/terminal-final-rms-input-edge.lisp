(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-final-rms-input-edge ()
  (let* ((shell "u_machine.u_machine.u_token_shell.")
         (rms (concatenate 'string shell "u_final_rmsnorm.")))
    `(defsvtv$ fq468-final-rms-input-edge :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string shell "rst_n") reset-low :cond rl-c :output rl-seen)
          (,(concatenate 'string shell "state_q") shell-phase :cond shell-c :output shell-seen)
          (,(concatenate 'string shell "last_hidden_valid_q") hidden-valid :cond hidden-c :output hidden-seen)
          (,(concatenate 'string shell "layer5_exponent_q") offered-exponent :cond exp-c :output exp-seen)
          (,(concatenate 'string shell "stream_index_q") shell-row :cond srow-c :output srow-seen)
          (,(concatenate 'string shell "layer5_read_q") word :cond word-c :output word-seen)
          (,(concatenate 'string shell "model_lock_i") locked :cond lock-c :output lock-seen)
          (,(concatenate 'string shell "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string shell "fail_q") shell-fail :cond fail-c :output fail-seen)
          (,(concatenate 'string shell "upstream_fault_i") upstream :cond up-c :output up-seen)
          (,(concatenate 'string shell "child_fault") child-fault :cond cf-c :output cf-seen)
          (,(concatenate 'string shell "lock_fault") lock-fault :cond lf-c :output lf-seen)
          (,(concatenate 'string shell "watchdog_fault") watchdog :cond wd-c :output wd-seen)
          (,(concatenate 'string shell "public_protocol_fault") public-fault :cond pub-c :output pub-seen)
          (,(concatenate 'string shell "private_protocol_fault") private-fault :cond priv-c :output priv-seen)
          (,(concatenate 'string rms "state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string rms "compute_cycles_q") elapsed :cond elapsed-c :output elapsed-seen)
          (,(concatenate 'string rms "range_fault_o") fault :cond fault-c :output fault-seen)
          (,(concatenate 'string rms "norm_fault") norm-fault :cond nf-c :output nf-seen)
          (,(concatenate 'string rms "norm_result_valid") norm-result :cond nr-c :output nr-seen)
          (,(concatenate 'string rms "norm_done_valid") norm-done :cond nd-c :output nd-seen)
          (,(concatenate 'string rms "sqrt_response_valid") root-response :cond root-c :output root-seen)
          (,(concatenate 'string rms "div_response_valid") div-response :cond div-c :output div-seen)
          (,(concatenate 'string rms "capture_index_q") row :cond row-c :output row-seen)
          (,(concatenate 'string rms "selector_q") selector :cond sel-c :output sel-seen)
          (,(concatenate 'string rms "lane_index_q") lane :cond lane-c :output lane-seen))
         :outputs
         ((,(concatenate 'string shell "rms_start_transfer") start-transfer)
          (,(concatenate 'string rms "start_ready_o") start-ready)
          (,(concatenate 'string rms "fixed_layer_i") offered-layer)
          (,(concatenate 'string rms "fixed_norm_kind_i") offered-kind)
          (,(concatenate 'string rms "input_valid_i") input-valid)
          (,(concatenate 'string rms "input_ready_o") input-ready)
          (,(concatenate 'string rms "input_row_index_i") input-row)
          (,(concatenate 'string rms "input_mantissa_i") input-word)
          (,(concatenate 'string rms "input_last_i") input-last)
          (,(concatenate 'string rms "vector_write_enable") write)
          (,(concatenate 'string rms "vector_read_enable") read)
          (,(concatenate 'string rms "u_norm_rom.read_i") rom-read)
          (,(concatenate 'string rms "rom_address") rom-address)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,(concatenate 'string shell "rst_n") reset-rise :cond rr-c :output rr-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,(concatenate 'string shell "rst_n") reset-after :cond ra-c :output ra-seen))
         :outputs
         ((,(concatenate 'string shell "state_q") next-shell)
          (,(concatenate 'string shell "stream_index_q") next-shell-row)
          (,(concatenate 'string shell "capture_index_q") next-output-row)
          (,(concatenate 'string shell "fail_q") next-shell-fail)
          (,(concatenate 'string rms "state_q") next-phase)
          (,(concatenate 'string rms "layer_q") next-layer)
          (,(concatenate 'string rms "selector_q") next-selector)
          (,(concatenate 'string rms "input_exponent_q") next-exponent)
          (,(concatenate 'string rms "capture_index_q") next-row)
          (,(concatenate 'string rms "lane_index_q") next-lane)
          (,(concatenate 'string rms "square_sum_q") next-square-sum)
          (,(concatenate 'string rms "compute_cycles_q") next-elapsed)
          (,(concatenate 'string rms "range_fault_o") next-fault)))))))

(fq468-define-final-rms-input-edge)

(defmacro fq468-final-rms-input-theorem (name algebra vars bindings outputs conclusion &optional (hyp 't))
  `(progn
     (make-event
      '(def-svtv-generalized-thm ,algebra
         :svtv fq468-final-rms-input-edge :svtv-spec fq468-final-rms-input-edge-spec
         :input-vars () :spec-override-vars () :override-vars ,vars
         :override-var-bindings ,bindings :unsigned-byte-hyps t
         :output-vars ,outputs :hyp ,hyp :concl ,conclusion))
     (make-event
      '(def-svtv-to-fsm-thm ,name :svtv-spec-thmname ,algebra
         :eliminate-override-vars :all :rule-classes nil))))

(defmacro fq468-final-rms-live-input-theorem (name algebra vars bindings outputs conclusion &optional (hyp 't))
  `(fq468-final-rms-input-theorem ,name ,algebra ,vars
     ((reset-low 1) (reset-rise 1) (reset-after 1) (locked 1) (clear 0)
      (shell-fail 0) (upstream 0) (child-fault 0) (lock-fault 0) (watchdog 0)
      (public-fault 0) (private-fault 0) (fault 0) (norm-fault 0)
      (norm-result 0) (norm-done 0) (root-response 0) (div-response 0) ,@bindings)
     ,outputs ,conclusion ,hyp))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-final-rms-input-edge-data)
 (make-event
  '(def-svtv-refinement fq468-final-rms-input-edge fq468-final-rms-input-edge-data
     :svtv-spec fq468-final-rms-input-edge-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (fq468-final-rms-live-input-theorem
  fq468-g50-final-rms-start-accepts-layer-five-with-selector-twelve
  fq468-final-rms-start-accept-algebra
  (offered-exponent) ((shell-phase 11) (phase 0) (hidden-valid 1) (elapsed 0))
  (start-transfer start-ready offered-layer offered-kind input-valid write
                  next-shell next-shell-row next-shell-fail next-phase next-layer
                  next-selector next-exponent next-row next-lane next-square-sum next-elapsed next-fault)
  (and (equal start-transfer 1) (equal start-ready 1) (equal offered-layer 5) (equal offered-kind 2)
       (equal input-valid 0) (equal write 0)
       (equal next-shell 12) (equal next-shell-row 0) (equal next-shell-fail 0)
       (equal next-phase 1) (equal next-layer 5) (equal next-selector 12)
       (equal next-exponent offered-exponent) (equal next-row 0) (equal next-lane 0)
       (equal next-square-sum 0) (equal next-elapsed 0) (equal next-fault 0))
  (signed-byte-p 6 (logext 8 offered-exponent)))
 (fq468-final-rms-live-input-theorem
  fq468-g50-final-rms-read-holds-the-child-ingress-cursor
  fq468-final-rms-read-keeps-capture-algebra
  (shell-row row elapsed) ((shell-phase 12) (phase 1))
  (input-valid input-ready write next-shell next-shell-row next-shell-fail
               next-phase next-row next-elapsed next-fault)
  (and (equal input-valid 0) (equal input-ready 1) (equal write 0)
       (equal next-shell 13) (equal next-shell-row shell-row) (equal next-shell-fail 0)
       (equal next-phase 1) (equal next-row row) (equal next-elapsed (+ 1 elapsed)) (equal next-fault 0))
  (< elapsed 1999999))
 (fq468-final-rms-live-input-theorem
  fq468-g50-final-rms-send-writes-the-selected-layer-five-word
  fq468-final-rms-send-captures-layer-five-algebra
  (shell-row row word elapsed) ((shell-phase 13) (phase 1))
  (input-valid input-ready input-last write next-shell next-shell-row next-shell-fail
               next-phase next-row next-elapsed next-fault)
  (let ((last (equal row 255)))
    (and (equal input-valid 1) (equal input-ready 1)
         (equal input-last (if last 1 0)) (equal write 1)
         (equal next-shell (if last 14 12)) (equal next-shell-row (if last 0 (+ 1 row)))
         (equal next-shell-fail 0)
         (equal next-phase (if last 2 1)) (equal next-row (if last 255 (+ 1 row)))
         (equal next-elapsed (+ 1 elapsed)) (equal next-fault 0)))
  (and (equal shell-row row) (not (equal word 32768)) (< elapsed 1999999)))
 (fq468-final-rms-live-input-theorem
  fq468-g50-final-rms-last-write-opens-the-square-scan-at-zero
  fq468-final-rms-last-input-opens-square-scan-algebra
  (word elapsed) ((shell-phase 13) (phase 1) (shell-row 255) (row 255))
  (write next-shell next-phase next-lane next-square-sum next-output-row next-fault)
  (and (equal write 1) (equal next-shell 14) (equal next-phase 2)
       (equal next-lane 0) (equal next-square-sum 0) (equal next-output-row 0) (equal next-fault 0))
  (and (not (equal word 32768)) (< elapsed 1999999)))
 (fq468-final-rms-input-theorem
  fq468-g50-final-rms-lane-read-selects-the-detached-gamma-row fq468-final-rms-gamma-address-algebra
  (lane) ((phase 8) (selector 12))
  (read rom-read rom-address)
  (and (equal read 1) (equal rom-read 1) (equal rom-address (+ 3072 lane)))))
