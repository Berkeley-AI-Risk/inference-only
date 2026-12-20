(in-package "SV")

(include-book "residual-hidden-memory" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-guard-hash-control-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-terminal-hidden-read-ports ()
  (let* ((path "u_machine.u_machine.u_six_layers.u_datapath.")
         (inputs '(("clear_i" clear clear-c clear-seen nil)
                   ("engine_state_q" engine engine-c engine-seen nil)
                   ("fault_q" fault fault-c fault-seen nil)
                   ("private_ingress_write_i" ingress ingress-c ingress-seen nil)
                   ("private_result_index_i" index index-c index-seen nil)
                   ("hidden_ram_read_data" word word-c word-seen nil)
                   ("hidden_exponent_q" code code-c code-seen nil))))
    `(defsvtv$ fq468-terminal-hidden-read-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides ,(fq468-kv-hash-register-ports path inputs nil)
         :outputs ((,(concatenate 'string path "hidden_ram_read_enable") read-enable)
                   (,(concatenate 'string path "hidden_ram_read_address") read-row)
                   (,(concatenate 'string path "hidden_ram_write_enable") write-enable)
                   (,(concatenate 'string path "private_result_mantissa_o") result-word)
                   (,(concatenate 'string path "private_result_exponent_o") result-code)))))))

(fq468-define-terminal-hidden-read-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-terminal-hidden-read-data)
 (make-event
  '(def-svtv-refinement fq468-terminal-hidden-read-ports fq468-terminal-hidden-read-data
     :svtv-spec fq468-terminal-hidden-read-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-terminal-hidden-read-algebra
     :svtv fq468-terminal-hidden-read-ports :svtv-spec fq468-terminal-hidden-read-spec
     :input-vars () :spec-override-vars () :override-vars (index word code)
     :override-var-bindings ((clear 0) (engine 0) (fault 0) (ingress 0))
     :unsigned-byte-hyps t
     :output-vars (read-enable read-row write-enable result-word result-code)
     :concl (and (equal read-enable 1) (equal read-row index) (equal write-enable 0)
                 (equal result-word word) (equal result-code code))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-terminal-idle-datapath-reads-the-selected-hidden-word-and-exponent
     :svtv-spec-thmname fq468-terminal-hidden-read-algebra
     :eliminate-override-vars :all :rule-classes nil)))
