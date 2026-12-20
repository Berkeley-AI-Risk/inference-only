(in-package "SV")

(include-book "embedding-rms-exponent-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defun fq468-ingress-exponent-overrides (path entries)
  (if (endp entries)
      nil
    (let ((entry (car entries)))
      (cons (list (concatenate 'string path (first entry)) (second entry)
                  :cond (third entry) :output (fourth entry))
            (fq468-ingress-exponent-overrides path (cdr entries))))))

(defmacro fq468-define-ingress-exponent-latch (view data path reg extra-overrides)
  `(progn
    (defsvtv$ ,view :design *g50-board-design*
    :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
    :stages
    ((:label low :inputs (("core_clk_i" 0))
      :overrides
      ((,(concatenate 'string path "rst_n") reset :cond reset-test :output reset-seen)
       (,(concatenate 'string path "clear_i") clear :cond clear-test :output clear-seen)
       (,(concatenate 'string path "model_lock_i") lock :cond lock-test :output lock-seen)
       (,(concatenate 'string path reg) stored :cond stored-test :output stored-seen)
       ,@(fq468-ingress-exponent-overrides path extra-overrides)))
     (:label rise :inputs (("core_clk_i" 1))
      :overrides
      ((,(concatenate 'string path "rst_n") rise-reset :cond rise-reset-test :output rise-reset-seen)
       (,(concatenate 'string path "clear_i") rise-clear :cond rise-clear-test :output rise-clear-seen)
       (,(concatenate 'string path "model_lock_i") rise-lock :cond rise-lock-test :output rise-lock-seen)))
     (:label after :inputs (("core_clk_i" 0))
      :overrides ((,(concatenate 'string path "rst_n") after-reset :cond after-reset-test :output after-reset-seen))
      :outputs ((,(concatenate 'string path reg) next-exponent)))))
    (def-svtv-data-export ,data)))

(fq468-define-ingress-exponent-latch
 fq468-shell-embedding-exponent fq468-shell-embedding-exponent-data
 "u_machine.u_machine.u_token_shell." "embedding_exponent_q"
 (("state_q" phase phase-test phase-seen)
  ("capture_index_q" cursor cursor-test cursor-seen)
  ("embed_result_valid" offered offered-test offered-seen)
  ("embed_result_index" row row-test row-seen)
  ("embed_result_last" last last-test last-seen)
  ("embed_result_mantissa" word word-test word-seen)
  ("embed_result_exponent" exponent exponent-test exponent-seen)
  ("fail_q" fault fault-test fault-seen)
  ("child_fault" child-fault child-fault-test child-fault-seen)
  ("upstream_fault_i" upstream upstream-test upstream-seen)
  ("lock_fault" lock-fault lock-fault-test lock-fault-seen)
  ("watchdog_fault" watchdog watchdog-test watchdog-seen)
  ("public_protocol_fault" public-fault public-fault-test public-fault-seen)
  ("private_protocol_fault" private-fault private-fault-test private-fault-seen)))

(fq468-define-ingress-exponent-latch
 fq468-layer-zero-sequence-exponent fq468-layer-zero-sequence-exponent-data
 "u_machine.u_machine.u_six_layers.u_sequence." "input_exponent_q"
 (("state_q" phase phase-test phase-seen)
  ("fault_q" fault fault-test fault-seen)
  ("start_valid_i" offered offered-test offered-seen)
  ("input_exponent_i" exponent exponent-test exponent-seen)
  ("prefixes_match" prefixes prefixes-test prefixes-seen)
  ("upstream_fault_i" upstream upstream-test upstream-seen)
  ("private_stage_fault_i" stage-fault stage-fault-test stage-fault-seen)
  ("private_stage_done_i" stage-done stage-done-test stage-done-seen)))

(fq468-define-ingress-exponent-latch
 fq468-layer-zero-datapath-exponent fq468-layer-zero-datapath-exponent-data
 "u_machine.u_machine.u_six_layers.u_datapath." "hidden_exponent_q"
 (("engine_state_q" phase phase-test phase-seen)
  ("fault_q" fault fault-test fault-seen)
  ("child_fault" child-fault child-fault-test child-fault-seen)
  ("upstream_fault_i" upstream upstream-test upstream-seen)
  ("stage_done_q" stage-done stage-done-test stage-done-seen)
  ("private_head_start_valid_i" head-start head-start-test head-start-seen)
  ("private_stage_valid_i" offered offered-test offered-seen)
  ("private_stage_i" stage stage-test stage-seen)
  ("private_layer_i" layer layer-test layer-seen)
  ("private_initial_exponent_i" exponent exponent-test exponent-seen)
  ("transaction_seen_q" prior prior-test prior-seen)
  ("expected_stage_q" expected-stage expected-stage-test expected-stage-seen)
  ("expected_layer_q" expected-layer expected-layer-test expected-layer-seen)))

(defmacro fq468-prove-ingress-exponent-latch (view spec event algebra vars bindings hyp value)
  `(progn
     (make-event
      '(def-svtv-generalized-thm ,algebra
        :svtv ,view :svtv-spec ,spec
        :input-vars () :spec-override-vars () :override-vars ,vars
        :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1) (clear 0) (rise-clear 0) ,@bindings)
        :unsigned-byte-hyps t :output-vars (next-exponent)
        :hyp ,hyp :concl (equal next-exponent ,value)))
     (make-event
      '(def-svtv-to-fsm-thm ,event :svtv-spec-thmname ,algebra
        :eliminate-override-vars :all :rule-classes nil))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-refinement fq468-shell-embedding-exponent fq468-shell-embedding-exponent-data
    :svtv-spec fq468-shell-embedding-exponent-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-refinement fq468-layer-zero-sequence-exponent fq468-layer-zero-sequence-exponent-data
    :svtv-spec fq468-layer-zero-sequence-exponent-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-refinement fq468-layer-zero-datapath-exponent fq468-layer-zero-datapath-exponent-data
    :svtv-spec fq468-layer-zero-datapath-exponent-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (fq468-prove-ingress-exponent-latch
  fq468-shell-embedding-exponent fq468-shell-embedding-exponent-spec
  fq468-g50-shell-first-embedding-result-records-its-exponent fq468-shell-embedding-loads-exponent-algebra
  (word exponent)
  ((lock 1) (rise-lock 1) (phase 3) (cursor 0) (offered 1) (row 0) (last 0)
   (fault 0) (child-fault 0) (upstream 0) (lock-fault 0) (watchdog 0) (public-fault 0) (private-fault 0))
  (not (equal word 32768)) exponent)
 (fq468-prove-ingress-exponent-latch
  fq468-shell-embedding-exponent fq468-shell-embedding-exponent-spec
  fq468-g50-shell-keeps-the-exponent-after-row-zero fq468-shell-embedding-holds-exponent-algebra
  (phase cursor stored) ()
  (or (not (equal phase 3)) (not (equal cursor 0))) stored)
 (fq468-prove-ingress-exponent-latch
  fq468-layer-zero-sequence-exponent fq468-layer-zero-sequence-exponent-spec
  fq468-g50-sequence-start-records-the-offered-embedding-exponent fq468-sequence-loads-exponent-algebra
  (exponent)
  ((lock 1) (rise-lock 1) (phase 0) (fault 0) (offered 1) (prefixes 1)
   (upstream 0) (stage-fault 0) (stage-done 0))
  (signed-byte-p 6 (logext 8 exponent)) exponent)
 (fq468-prove-ingress-exponent-latch
  fq468-layer-zero-sequence-exponent fq468-layer-zero-sequence-exponent-spec
  fq468-g50-sequence-keeps-the-exponent-through-ingress fq468-sequence-holds-exponent-algebra
  (phase stored) () (not (equal phase 0)) stored)
 (fq468-prove-ingress-exponent-latch
  fq468-layer-zero-datapath-exponent fq468-layer-zero-datapath-exponent-spec
  fq468-g50-layer-zero-first-stage-records-the-sequence-exponent fq468-datapath-loads-exponent-algebra
  (exponent)
  ((lock 1) (rise-lock 1) (phase 0) (fault 0) (child-fault 0) (upstream 0)
   (stage-done 0) (head-start 0) (offered 1) (stage 0) (layer 0) (prior 0)
   (expected-stage 0) (expected-layer 0))
  t exponent)
 (fq468-prove-ingress-exponent-latch
  fq468-layer-zero-datapath-exponent fq468-layer-zero-datapath-exponent-spec
  fq468-g50-layer-zero-datapath-keeps-the-exponent-through-rms fq468-datapath-holds-exponent-algebra
  (stored) ((phase 1)) t stored))
