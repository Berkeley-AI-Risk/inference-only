(in-package "SV")

(include-book "layer-successor-kv-commit-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-kv-persisted-owner-ports ()
  (let* ((path "u_machine.u_machine.u_six_layers.u_datapath.u_kv_cache.")
         (reset (concatenate 'string path "reset_n"))
         (clear (concatenate 'string path "clear_i"))
         (valid (concatenate 'string path "commit_valid_i"))
         (terminal (concatenate 'string path "terminal_fault_event"))
         (registers '(("pending_persisted_q" persisted persisted-c persisted-seen next-persisted)
                      ("pending_layer_q" layer layer-c layer-seen next-layer)
                      ("pending_position_q" position position-c position-seen next-position)
                      ("committed_prefix_q" prefix prefix-c prefix-seen next-prefix))))
    `(defsvtv$ fq468-kv-persisted-owner-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides ((,reset reset-low :cond reset-low-c :output reset-low-seen)
                     (,clear clear-low :cond clear-low-c :output clear-low-seen)
                     (,valid valid-low :cond valid-low-c :output valid-low-seen)
                     (,terminal terminal-low :cond terminal-low-c :output terminal-low-seen)
                     (,(concatenate 'string path "state_q") phase :cond phase-c :output phase-seen)
                     ,@(fq468-kv-hash-register-ports path registers nil)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,reset reset-rise :cond reset-rise-c :output reset-rise-seen)
                     (,clear clear-rise :cond clear-rise-c :output clear-rise-seen)
                     (,terminal terminal-rise :cond terminal-rise-c :output terminal-rise-seen)
                     (,valid valid-rise :cond valid-rise-c :output valid-rise-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,reset reset-after :cond reset-after-c :output reset-after-seen))
         :outputs (,@(fq468-kv-hash-register-ports path registers t)))))))

(fq468-define-kv-persisted-owner-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-kv-persisted-owner-data)
 (make-event
  '(def-svtv-refinement fq468-kv-persisted-owner-ports fq468-kv-persisted-owner-data
     :svtv-spec fq468-kv-persisted-owner-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-kv-persisted-owner-retention-algebra
     :svtv fq468-kv-persisted-owner-ports :svtv-spec fq468-kv-persisted-owner-spec
     :input-vars () :spec-override-vars () :override-vars (phase layer position prefix)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                             (clear-low 0) (clear-rise 0) (valid-low 0) (valid-rise 0)
                             (terminal-low 0) (terminal-rise 0) (persisted 1))
     :unsigned-byte-hyps t
     :hyp (member-equal phase '(4 5 6 7))
     :output-vars (next-persisted next-layer next-position next-prefix)
     :concl (and (equal next-persisted 1)
                 (equal next-layer layer) (equal next-position position)
                 (equal next-prefix prefix))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-pending-cache-owner-and-prefixes-survive-attention-clocks
     :svtv-spec-thmname fq468-kv-persisted-owner-retention-algebra
     :eliminate-override-vars :all :rule-classes nil)))
