(in-package "SV")

(include-book "attention-o-residual-sequence-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-terminal-sequence-stream-ports ()
  (let* ((path "u_machine.u_machine.u_six_layers.u_sequence.")
         (reset (concatenate 'string path "rst_n"))
         (wires '(("clear_i" clear clear-c clear-seen nil)
                  ("protocol_fault" protocol protocol-c protocol-seen nil)
                  ("private_stage_done_i" retired retired-c retired-seen nil)
                  ("result_ready_i" ready ready-c ready-seen nil)
                  ("private_result_mantissa_i" word word-c word-seen nil)
                  ("private_result_exponent_i" source source-c source-seen nil)))
         (registers '(("state_q" phase phase-c phase-seen next-phase)
                      ("stage_q" stage stage-c stage-seen next-stage)
                      ("layer_q" layer layer-c layer-seen next-layer)
                      ("position_q" position position-c position-seen next-position)
                      ("stream_index_q" row row-c row-seen next-row)
                      ("result_exponent_q" code code-c code-seen next-code)
                      ("fault_q" fault fault-c fault-seen next-fault))))
    `(defsvtv$ fq468-terminal-sequence-stream-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides ((,reset reset-low :cond reset-low-c :output reset-low-seen)
                     ,@(fq468-kv-hash-register-ports path wires nil)
                     ,@(fq468-kv-hash-register-ports path registers nil))
         :outputs ((,(concatenate 'string path "private_result_index_o") requested-row)
                   (,(concatenate 'string path "result_valid_o") valid)
                   (,(concatenate 'string path "result_index_o") offered-row)
                   (,(concatenate 'string path "result_mantissa_o") offered-word)
                   (,(concatenate 'string path "result_exponent_o") offered-code)
                   (,(concatenate 'string path "result_last_o") last-row)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,reset reset-rise :cond reset-rise-c :output reset-rise-seen)
                     (,(concatenate 'string path "clear_i") clear-rise :cond clear-rise-c :output clear-rise-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,reset reset-after :cond reset-after-c :output reset-after-seen))
         :outputs ,(fq468-kv-hash-register-ports path registers t))))))

(fq468-define-terminal-sequence-stream-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-terminal-sequence-stream-data)
 (make-event
  '(def-svtv-refinement fq468-terminal-sequence-stream-ports fq468-terminal-sequence-stream-data
     :svtv-spec fq468-terminal-sequence-stream-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-terminal-layer-five-retirement-algebra
     :svtv fq468-terminal-sequence-stream-ports :svtv-spec fq468-terminal-sequence-stream-spec
     :input-vars () :spec-override-vars () :override-vars (source position)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1) (clear 0) (clear-rise 0)
                             (protocol 0) (fault 0) (layer 5) (stage 15) (phase 3) (retired 1))
     :unsigned-byte-hyps t
     :output-vars (valid next-phase next-stage next-layer next-position next-row next-code next-fault)
     :concl (and (equal valid 0) (equal next-phase 6) (equal next-stage 15)
                 (equal next-layer 5) (equal next-position position) (equal next-row 0)
                 (equal next-code source) (equal next-fault 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-layer-five-retirement-starts-the-owned-hidden-stream
     :svtv-spec-thmname fq468-terminal-layer-five-retirement-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-terminal-layer-five-stream-algebra
     :svtv fq468-terminal-sequence-stream-ports :svtv-spec fq468-terminal-sequence-stream-spec
     :input-vars () :spec-override-vars () :override-vars (phase position ready word source row code)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1) (clear 0) (clear-rise 0)
                             (protocol 0) (fault 0) (layer 5) (stage 15))
     :unsigned-byte-hyps t :hyp (member-equal phase '(4 6))
     :output-vars (requested-row valid offered-row offered-word offered-code last-row
                   next-phase next-stage next-layer next-position next-row next-code next-fault)
     :concl (let* ((offering (equal phase 4))
                   (bad (and offering (or (not (equal code source)) (equal word 32768))))
                   (take (and offering (equal ready 1) (not bad)))
                   (last (and take (equal row 255))))
              (and (equal requested-row row)
                   (equal valid (if offering 1 0))
                   (equal offered-row row)
                   (equal offered-word (if offering word 0))
                   (equal offered-code (if offering code 0))
                   (equal last-row (if (and offering (equal row 255)) 1 0))
                   (equal next-phase (cond (bad 7) (last 2) (take 6) (t 4)))
                   (equal next-stage (if last 16 15))
                   (equal next-layer 5) (equal next-position position)
                   (equal next-row (cond (last 0) (take (+ 1 row)) (t row)))
                   (equal next-code code) (equal next-fault (if bad 1 0))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-layer-five-result-stream-holds-or-advances-the-physical-row
     :svtv-spec-thmname fq468-terminal-layer-five-stream-algebra
     :eliminate-override-vars :all :rule-classes nil)))
