(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-terminal-rms-capture ()
  (let ((p "u_machine.u_machine.u_token_shell."))
    `(defsvtv$ fq468-terminal-rms-capture :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string p "rst_n") rst-low :cond rl-c :output rl-seen)
          (,(concatenate 'string p "state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string p "capture_index_q") row :cond row-c :output row-seen)
          (,(concatenate 'string p "stream_index_q") stream :cond stream-c :output stream-seen)
          (,(concatenate 'string p "layer5_read_q") source-word :cond sw-c :output sw-seen)
          (,(concatenate 'string p "rms_input_ready") input-ready :cond ir-c :output ir-seen)
          (,(concatenate 'string p "rms_result_valid") valid :cond valid-c :output valid-seen)
          (,(concatenate 'string p "rms_result_index") result-row :cond result-c :output result-seen)
          (,(concatenate 'string p "rms_result_mantissa") word :cond word-c :output word-seen)
          (,(concatenate 'string p "rms_result_exponent") result-exp :cond exp-c :output exp-seen)
          (,(concatenate 'string p "rms_result_last") tail :cond tail-c :output tail-seen)
          (,(concatenate 'string p "final_norm_exponent_q") stored-exp :cond stored-c :output stored-seen)
          (,(concatenate 'string p "rms_done_valid") done-valid :cond done-c :output done-seen)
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
         ((,(concatenate 'string p "rms_result_ready") result-ready)
          (,(concatenate 'string p "rms_result_transfer") result-transfer)
          (,(concatenate 'string p "rms_done_transfer") done-transfer)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,(concatenate 'string p "rst_n") rst-rise :cond rr-c :output rr-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,(concatenate 'string p "rst_n") rst-after :cond ra-c :output ra-seen))
         :outputs ((,(concatenate 'string p "state_q") next-phase)
                   (,(concatenate 'string p "capture_index_q") next-row)
                   (,(concatenate 'string p "fail_q") next-fail)
                   (,(concatenate 'string p "final_norm_exponent_q") next-exponent)))))))

(fq468-define-terminal-rms-capture)

(defmacro fq468-terminal-rms-capture-theorem (name algebra variables bindings outputs conclusion &optional (hyp 't))
  `(progn
     (make-event
      '(def-svtv-generalized-thm ,algebra
         :svtv fq468-terminal-rms-capture :svtv-spec fq468-terminal-rms-capture-spec
         :input-vars () :spec-override-vars () :override-vars ,variables
         :override-var-bindings ((rst-low 1) (rst-rise 1) (rst-after 1)
                                 (clear 0) (locked 1) (fail 0) (upstream 0) (child-fault 0)
                                 (lock-fault 0) (watchdog 0) (public-fault 0) (private-fault 0)
                                 ,@bindings)
         :unsigned-byte-hyps t :output-vars ,outputs :hyp ,hyp :concl ,conclusion))
     (make-event
      '(def-svtv-to-fsm-thm ,name :svtv-spec-thmname ,algebra
         :eliminate-override-vars :all :rule-classes nil))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-terminal-rms-capture-data)
 (make-event
  '(def-svtv-refinement fq468-terminal-rms-capture fq468-terminal-rms-capture-data
     :svtv-spec fq468-terminal-rms-capture-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (fq468-terminal-rms-capture-theorem
  fq468-g50-final-rms-last-input-initializes-the-result-cursor fq468-final-rms-capture-entry-algebra
  (source-word) ((phase 13) (stream 255) (input-ready 1))
  (next-phase next-row next-fail)
  (and (equal next-phase 14) (equal next-row 0) (equal next-fail 0))
  (not (equal source-word 32768)))
 (fq468-terminal-rms-capture-theorem
  fq468-g50-final-rms-result-transfer-checks-and-advances-the-capture fq468-final-rms-capture-result-algebra
  (row valid result-row word result-exp tail stored-exp) ((phase 14))
  (result-ready result-transfer next-phase next-row next-fail next-exponent)
  (let* ((take (equal valid 1))
         (last (equal row 255))
         (bad (and take (or (not (equal result-row row))
                            (not (equal tail (if last 1 0)))
                            (equal word 32768)
                            (and (not (equal row 0)) (not (equal result-exp stored-exp)))))))
    (and (equal result-ready 1) (equal result-transfer valid)
         (equal next-phase (cond (bad 31) ((and take last) 15) (t 14)))
         (equal next-row (cond ((or bad (not take)) row) (last 0) (t (+ 1 row))))
         (equal next-fail (if bad 1 0))
         (equal next-exponent (if (and take (not bad) (equal row 0)) result-exp stored-exp)))))
 (fq468-terminal-rms-capture-theorem
  fq468-g50-final-rms-done-releases-the-retained-frame-to-head-start fq468-final-rms-capture-done-algebra
  (done-valid stored-exp) ((phase 15))
  (done-transfer next-phase next-fail next-exponent)
  (and (equal done-transfer done-valid) (equal next-phase (if (equal done-valid 1) 16 15))
       (equal next-fail 0) (equal next-exponent stored-exp))))
