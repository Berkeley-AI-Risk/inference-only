(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-kv-write-calendar-ports ()
  (let ((p "u_machine.u_machine.u_six_layers.u_datapath.u_kv_cache."))
    `(defsvtv$ fq468-kv-write-calendar-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string p "reset_n") reset-low :cond reset-l-c :output reset-low-seen)
          (,(concatenate 'string p "clear_i") clear-low :cond clear-l-c :output clear-low-seen)
          (,(concatenate 'string p "terminal_fault_event") fault-low :cond fault-l-c :output fault-low-seen)
          (,(concatenate 'string p "state_q") cache-state :cond state-c :output state-seen)
          (,(concatenate 'string p "write_head_q") head :cond head-c :output head-seen)
          (,(concatenate 'string p "write_word_q") word :cond word-c :output word-seen)
          (,(concatenate 'string p "write_aborted_q") aborted :cond abort-c :output aborted-seen)
          (,(concatenate 'string p "pending_persisted_q") persisted :cond persisted-c :output persisted-seen)
          (,(concatenate 'string p "pending_layer_q") layer :cond layer-c :output layer-seen)
          (,(concatenate 'string p "pending_position_q") position :cond position-c :output position-seen)
          (,(concatenate 'string p "pending_key_exponents_q") key-exponents :cond key-c :output ke-seen)
          (,(concatenate 'string p "pending_value_exponents_q") value-exponents :cond value-c :output ve-seen)
          (,(concatenate 'string p "committed_prefix_q") prefixes :cond prefixes-c :output prefixes-seen)
          (,(concatenate 'string p "kv_write_req_valid_o") request-valid :cond req-v-c :output request-valid-seen)
          (,(concatenate 'string p "kv_write_req_ready_i") request-ready :cond req-r-c :output request-ready-seen)
          (,(concatenate 'string p "kv_write_cpl_valid_i") completion-valid :cond cpl-v-c :output completion-valid-seen)
          (,(concatenate 'string p "kv_write_cpl_fault_i") completion-fault :cond cpl-f-c :output completion-fault-seen))
         :outputs ((,(concatenate 'string p "kv_write_cpl_ready_o") completion-ready-seen)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides
         ((,(concatenate 'string p "reset_n") reset-rise :cond reset-r-c :output reset-rise-seen)
          (,(concatenate 'string p "clear_i") clear-rise :cond clear-r-c :output clear-rise-seen)
          (,(concatenate 'string p "terminal_fault_event") fault-rise :cond fault-r-c :output fault-rise-seen)
          (,(concatenate 'string p "kv_write_req_valid_o") rise-request-valid :cond req-v-r-c :output rise-request-valid-seen)
          (,(concatenate 'string p "kv_write_req_ready_i") rise-request-ready :cond req-r-r-c :output rise-request-ready-seen)
          (,(concatenate 'string p "kv_write_cpl_valid_i") rise-completion-valid :cond cpl-v-r-c :output rise-completion-valid-seen)
          (,(concatenate 'string p "kv_write_cpl_fault_i") rise-completion-fault :cond cpl-f-r-c :output rise-completion-fault-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,(concatenate 'string p "reset_n") reset-after :cond reset-a-c :output reset-after-seen))
         :outputs
         ((,(concatenate 'string p "state_q") next-state)
          (,(concatenate 'string p "write_head_q") next-head)
          (,(concatenate 'string p "write_word_q") next-word)
          (,(concatenate 'string p "write_aborted_q") next-aborted)
          (,(concatenate 'string p "pending_persisted_q") next-persisted)
          (,(concatenate 'string p "pending_layer_q") next-layer)
          (,(concatenate 'string p "pending_position_q") next-position)
          (,(concatenate 'string p "pending_key_exponents_q") next-key-exponents)
          (,(concatenate 'string p "pending_value_exponents_q") next-value-exponents)
          (,(concatenate 'string p "committed_prefix_q") next-prefixes)))))))

(fq468-define-kv-write-calendar-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-kv-write-calendar-data)
 (make-event
  '(def-svtv-refinement fq468-kv-write-calendar-ports fq468-kv-write-calendar-data
     :svtv-spec fq468-kv-write-calendar-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-kv-write-calendar-transition
     :svtv fq468-kv-write-calendar-ports :svtv-spec fq468-kv-write-calendar-spec
     :input-vars () :spec-override-vars ()
     :override-vars (cache-state head word layer position key-exponents value-exponents prefixes
                     request-valid request-ready completion-valid completion-fault)
     :override-var-bindings ((reset-low 1) (clear-low 0) (fault-low 0)
                             (reset-rise 1) (clear-rise 0) (fault-rise 0) (reset-after 1)
                             (aborted 0) (persisted 0)
                             (rise-request-valid request-valid) (rise-request-ready request-ready)
                             (rise-completion-valid completion-valid) (rise-completion-fault completion-fault))
     :unsigned-byte-hyps t
     :output-vars (completion-ready-seen next-state next-head next-word next-aborted next-persisted
                   next-layer next-position next-key-exponents next-value-exponents next-prefixes)
     :hyp (and (or (equal cache-state 2) (equal cache-state 3))
               (< word 9)
               (or (equal completion-valid 0) (equal completion-fault 0)))
     :concl (let* ((issuing (and (equal cache-state 2) (equal request-valid 1) (equal request-ready 1)))
                   (retiring (and (equal cache-state 3) (equal completion-valid 1)))
                   (last (and retiring (equal head 1) (equal word 8))))
              (and (equal completion-ready-seen (if (equal cache-state 3) 1 0))
                   (equal next-state (cond (issuing 3) (retiring (if last 4 2)) (t cache-state)))
                   (equal next-head (if (and retiring (equal word 8)) 1 head))
                   (equal next-word (cond ((not retiring) word) ((< word 8) (+ 1 word)) (last 8) (t 0)))
                   (equal next-aborted 0)
                   (equal next-persisted (if last 1 0))
                   (equal next-layer layer)
                   (equal next-position position)
                   (equal next-key-exponents key-exponents)
                   (equal next-value-exponents value-exponents)
                   (equal next-prefixes prefixes)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-write-clock-advances-only-the-issued-or-completed-word
     :svtv-spec-thmname fq468-kv-write-calendar-transition
     :eliminate-override-vars :all :rule-classes nil)))
