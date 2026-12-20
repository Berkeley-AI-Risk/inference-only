(in-package "SV")

(include-book "kv-guard-hash-control-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-successor-kv-commit-ports ()
  (let* ((path "u_machine.u_machine.u_six_layers.u_datapath.u_kv_cache.")
         (reset (concatenate 'string path "reset_n"))
         (clear (concatenate 'string path "clear_i"))
         (terminal (concatenate 'string path "terminal_fault_event"))
         (controls '(("commit_valid_i" valid valid-c valid-seen nil)
                     ("commit_layer_i" layer layer-c layer-seen nil)
                     ("commit_position_i" position position-c position-seen nil)
                     ("commit_consumed_q" consumed consumed-c consumed-seen nil)
                     ("attention_req_valid_i" attention attention-c attention-seen nil)
                     ("model_locked_i" locked locked-c lock-seen nil)
                     ("fault_q" fault fault-c fault-seen nil)
                     ("upstream_fault_i" upstream upstream-c upstream-seen nil)
                     ("endpoint_fault_i" endpoint endpoint-c endpoint-seen nil)
                     ("pending_layer_q" pending-layer pending-layer-c pending-layer-seen nil)
                     ("pending_position_q" pending-position pending-position-c pending-position-seen nil)
                     ("committed_prefix_q" prefix-memory prefix-memory-c prefix-memory-seen nil)))
         (registers '(("state_q" phase phase-c phase-seen next-phase)
                      ("pending_persisted_q" persisted persisted-c persisted-seen next-persisted))))
    `(defsvtv$ fq468-successor-kv-commit-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides ((,reset reset-low :cond reset-low-c :output reset-low-seen)
                     (,clear clear-low :cond clear-low-c :output clear-low-seen)
                     (,terminal terminal-low :cond terminal-low-c :output terminal-low-seen)
                     ,@(fq468-kv-hash-register-ports path controls nil)
                     ,@(fq468-kv-hash-register-ports path registers nil))
         :outputs ((,(concatenate 'string path "commit_ready_o") ready)
                   (,(concatenate 'string path "commit_legal") legal)
                   (,(concatenate 'string path "committed_prefixes_o") prefixes)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,reset reset-rise :cond reset-rise-c :output reset-rise-seen)
                     (,clear clear-rise :cond clear-rise-c :output clear-rise-seen)
                     (,terminal terminal-rise :cond terminal-rise-c :output terminal-rise-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,reset reset-after :cond reset-after-c :output reset-after-seen))
         :outputs ((,(concatenate 'string path "committed_prefixes_o") next-prefixes)
                   ,@(fq468-kv-hash-register-ports path registers t)))))))

(fq468-define-successor-kv-commit-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-successor-kv-commit-data)
 (make-event
  '(def-svtv-refinement fq468-successor-kv-commit-ports fq468-successor-kv-commit-data
     :svtv-spec fq468-successor-kv-commit-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-successor-kv-committed-prefix-algebra
     :svtv fq468-successor-kv-commit-ports :svtv-spec fq468-successor-kv-commit-spec
     :input-vars () :spec-override-vars () :override-vars (layer position pending-layer pending-position prefix-memory)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1) (clear-low 0) (clear-rise 0)
                             (terminal-low 0) (terminal-rise 0) (phase 4) (persisted 1)
                             (valid 1) (attention 0) (consumed 0)
                             (locked 1) (fault 0) (upstream 0) (endpoint 0))
     :unsigned-byte-hyps t
     :hyp (and (< layer 6) (< position 2048) (equal layer pending-layer) (equal position pending-position)
               (equal position (loghead 12 (logtail (* 12 (- 5 layer)) prefix-memory))))
     :output-vars (ready legal prefixes next-prefixes next-phase next-persisted)
     :concl (let ((shift (* 12 layer)))
              (and (equal ready 1) (equal legal 1)
                   (equal (loghead 12 (logtail shift prefixes)) position)
                   (equal next-prefixes
                          (logapp shift prefixes (logapp 12 (+ 1 position) (logtail (+ 12 shift) prefixes))))
                   (equal next-phase 0) (equal next-persisted 0)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-successor-cache-commit-updates-only-the-owned-physical-prefix
     :svtv-spec-thmname fq468-successor-kv-committed-prefix-algebra
     :eliminate-override-vars :all :rule-classes nil)))
