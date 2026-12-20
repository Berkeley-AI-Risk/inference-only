(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-kv-scratch-read-latches ()
  (let ((key "u_machine.u_machine.u_six_layers.u_datapath.u_key_state.")
        (value "u_machine.u_machine.u_six_layers.u_datapath.u_value_state."))
    `(defsvtv$ fq468-kv-scratch-read-latches :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string key "private_read_enable_i") key-enable :cond ke-c :output key-enable-seen)
          (,(concatenate 'string value "private_read_enable_i") value-enable :cond ve-c :output value-enable-seen)
          (,(concatenate 'string key "private_read_data_o") key-word :cond kw-c :output key-word-seen)
          (,(concatenate 'string value "private_read_data_o") value-word :cond vw-c :output value-word-seen)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides
         ((,(concatenate 'string key "private_read_enable_i") rise-key-enable :cond rke-c :output rise-key-enable-seen)
          (,(concatenate 'string value "private_read_enable_i") rise-value-enable :cond rve-c :output rise-value-enable-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :outputs
         ((,(concatenate 'string key "private_read_data_o") next-key-word)
          (,(concatenate 'string value "private_read_data_o") next-value-word)))))))

(fq468-define-kv-scratch-read-latches)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-kv-scratch-read-latches-data)
 (make-event
  '(def-svtv-refinement fq468-kv-scratch-read-latches fq468-kv-scratch-read-latches-data
     :svtv-spec fq468-kv-scratch-read-latches-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))

 (make-event
  '(def-svtv-generalized-thm fq468-kv-scratch-disabled-read-latch-algebra
     :svtv fq468-kv-scratch-read-latches :svtv-spec fq468-kv-scratch-read-latches-spec
     :input-vars () :spec-override-vars () :override-vars (key-word value-word)
     :override-var-bindings ((key-enable 0) (rise-key-enable 0) (value-enable 0) (rise-value-enable 0))
     :unsigned-byte-hyps t :output-vars (next-key-word next-value-word)
     :concl (and (equal next-key-word key-word) (equal next-value-word value-word))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-scratch-disabled-reads-keep-the-pair-latches
     :svtv-spec-thmname fq468-kv-scratch-disabled-read-latch-algebra
     :eliminate-override-vars :all :rule-classes nil)))
