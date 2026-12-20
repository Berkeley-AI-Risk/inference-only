(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-terminal-relay-shell
    (view ready latch exponent valid consumer-row consumer-word consumer-exponent consumer-last)
  (let ((p "u_machine.u_machine.u_token_shell."))
    `(defsvtv$ ,view :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string p "rst_n") rst-low :cond rl-c :output rl-seen)
          (,(concatenate 'string p "state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string p "stream_index_q") row :cond row-c :output row-seen)
          (,(concatenate 'string p ready) ready :cond ready-c :output ready-seen)
          (,(concatenate 'string p latch) word :cond word-c :output word-seen)
          (,(concatenate 'string p exponent) exponent :cond exponent-c :output exponent-seen)
          (,(concatenate 'string p "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string p "model_lock_i") locked :cond lock-c :output lock-seen)
          (,(concatenate 'string p "fail_q") fail :cond fail-c :output fail-seen)
          (,(concatenate 'string p "upstream_fault_i") upstream :cond up-c :output up-seen)
          (,(concatenate 'string p "child_fault") child-fault :cond child-c :output child-seen)
          (,(concatenate 'string p "lock_fault") lock-fault :cond lf-c :output lf-seen)
          (,(concatenate 'string p "watchdog_fault") watchdog :cond wd-c :output wd-seen)
          (,(concatenate 'string p "public_protocol_fault") public-fault :cond pub-c :output pub-seen)
          (,(concatenate 'string p "private_protocol_fault") private-fault :cond priv-c :output priv-seen))
         :outputs
         ((,(concatenate 'string p valid) input-valid)
          (,(concatenate 'string p consumer-row) input-row)
          (,(concatenate 'string p consumer-word) input-word)
          (,(concatenate 'string p consumer-exponent) input-exponent)
          (,(concatenate 'string p consumer-last) input-last)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,(concatenate 'string p "rst_n") rst-rise :cond rr-c :output rr-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,(concatenate 'string p "rst_n") rst-after :cond ra-c :output ra-seen))
         :outputs ((,(concatenate 'string p "state_q") next-phase)
                   (,(concatenate 'string p "stream_index_q") next-row)
                   (,(concatenate 'string p "fail_q") next-fail)
                   (,(concatenate 'string p exponent) next-exponent)))))))

(defmacro fq468-prove-terminal-relay-shell
    (view data spec name algebra read-name read-algebra read-phase send-phase completed-phase
     routed-data)
  `(progn
     (def-svtv-data-export ,data)
     (make-event '(def-svtv-refinement ,view ,data :svtv-spec ,spec :inclusive-overridekeys t
                   :fsm g50-candidate-board-fsm))
     (make-event
      '(def-svtv-generalized-thm ,algebra
         :svtv ,view :svtv-spec ,spec :input-vars () :spec-override-vars ()
         :override-vars (phase row ready word exponent)
         :override-var-bindings ((rst-low 1) (rst-rise 1) (rst-after 1)
                                 (clear 0) (locked 1) (fail 0) (upstream 0) (child-fault 0)
                                 (lock-fault 0) (watchdog 0) (public-fault 0) (private-fault 0))
         :unsigned-byte-hyps t
         :output-vars (input-valid ,@(and routed-data '(input-row input-word input-exponent)) input-last
                       next-phase next-row next-fail next-exponent)
         :hyp (member-equal phase '(,read-phase ,send-phase))
         :concl (let* ((send (equal phase ,send-phase))
                       (take (and send (equal ready 1)))
                       (bad (and take (equal word 32768)))
                       (last (equal row 255)))
                  (and (equal input-valid (if send 1 0))
                       ,@(and routed-data '((equal input-row row) (equal input-word word)
                                           (equal input-exponent exponent)))
                       (equal input-last (if last 1 0))
                       (equal next-phase (cond (bad 31)
                                               ((not take) ,send-phase)
                                               (last ,completed-phase)
                                               (t ,read-phase)))
                       (equal next-row (cond ((or bad (not take)) row) (last 0) (t (+ 1 row))))
                       (equal next-fail (if bad 1 0)) (equal next-exponent exponent)))))
     (make-event
      '(def-svtv-to-fsm-thm ,name :svtv-spec-thmname ,algebra
         :eliminate-override-vars :all :rule-classes nil))
     (make-event
      '(def-svtv-generalized-thm ,read-algebra
         :svtv ,view :svtv-spec ,spec :input-vars () :spec-override-vars ()
         :override-vars (row exponent)
         :override-var-bindings ((phase ,read-phase) (rst-low 1) (rst-rise 1) (rst-after 1)
                                 (clear 0) (locked 1) (fail 0) (upstream 0) (child-fault 0)
                                 (lock-fault 0) (watchdog 0) (public-fault 0) (private-fault 0))
         :unsigned-byte-hyps t
         :output-vars (input-valid ,@(and routed-data '(input-exponent)) next-phase next-row next-fail next-exponent)
         :concl (and (equal input-valid 0) ,@(and routed-data '((equal input-exponent exponent)))
                     (equal next-phase ,send-phase) (equal next-row row)
                     (equal next-fail 0) (equal next-exponent exponent))))
     (make-event
      '(def-svtv-to-fsm-thm ,read-name :svtv-spec-thmname ,read-algebra
         :eliminate-override-vars :all :rule-classes nil))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-define-terminal-relay-shell fq468-head-relay-shell
  "private_head_activation_ready_i" "final_norm_read_q" "final_norm_exponent_q"
  "private_head_activation_valid_o" "private_head_activation_index_o" "private_head_activation_mantissa_o"
  "private_head_activation_exponent_o" "private_head_activation_last_o")
 (fq468-prove-terminal-relay-shell
  fq468-head-relay-shell fq468-head-relay-shell-data fq468-head-relay-shell-spec
  fq468-g50-head-relay-shell-presents-and-retires-the-indexed-word fq468-head-relay-shell-algebra
  fq468-g50-head-relay-shell-read-opens-the-send-state fq468-head-relay-shell-read-algebra
  18 19 20 t)
 (fq468-define-terminal-relay-shell fq468-final-rms-relay-shell
  "rms_input_ready" "layer5_read_q" "layer5_exponent_q" "rms_input_valid"
  "u_final_rmsnorm.input_row_index_i" "u_final_rmsnorm.input_mantissa_i"
  "u_final_rmsnorm.input_exponent_i" "u_final_rmsnorm.input_last_i")
 (fq468-prove-terminal-relay-shell
  fq468-final-rms-relay-shell fq468-final-rms-relay-shell-data fq468-final-rms-relay-shell-spec
  fq468-g50-final-rms-relay-shell-presents-and-retires-the-indexed-word fq468-final-rms-relay-shell-algebra
  fq468-g50-final-rms-relay-shell-read-opens-the-send-state fq468-final-rms-relay-shell-read-algebra
  12 13 14 nil))
