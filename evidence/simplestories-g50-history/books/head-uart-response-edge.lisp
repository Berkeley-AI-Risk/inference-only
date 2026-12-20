(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-uart-frame" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-uart-response ()
  (let ((p "u_fixed_uart."))
    `(defsvtv$ fq468-uart-response-edge :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0) ("reset_n_i" rst-low))
         :overrides
         ((,(concatenate 'string p "state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string p "command_q") command :cond cmd-c :output cmd-seen)
          (,(concatenate 'string p "cmd_ready_i") command-ready :cond cr-c :output cr-seen)
          (,(concatenate 'string p "clear_pending_q") pending-clear :cond pc-c :output pc-seen)
          (,(concatenate 'string p "out_valid_i") result-valid :cond rv-c :output rv-seen)
          (,(concatenate 'string p "out_token_i") result-token :cond rt-c :output rt-seen)
          (,(concatenate 'string p "response_token_q") token :cond token-c :output token-seen)
          (,(concatenate 'string p "response_index_q") index :cond index-c :output index-seen)
          (,(concatenate 'string p "response_kind_q") kind :cond kind-c :output kind-seen)
          (,(concatenate 'string p "response_crc_q") crc :cond crc-c :output crc-seen)
          (,(concatenate 'string p "computed_response_crc") computed :cond cc-c :output cc-seen)
          (,(concatenate 'string p "tx_ready") byte-ready :cond br-c :output br-seen))
         :outputs
         ((,(concatenate 'string p "out_ready_o") result-ready)
          (,(concatenate 'string p "tx_valid") byte-valid)
          (,(concatenate 'string p "tx_byte") byte)))
        (:label rise :inputs (("core_clk_i" 1) ("reset_n_i" rst-rise)))
        (:label after :inputs (("core_clk_i" 0) ("reset_n_i" rst-after))
         :outputs
         ((,(concatenate 'string p "state_q") next-phase)
          (,(concatenate 'string p "clear_pending_q") next-clear)
          (,(concatenate 'string p "response_index_q") next-index)
          (,(concatenate 'string p "response_kind_q") next-kind)
          (,(concatenate 'string p "response_token_q") next-token)
          (,(concatenate 'string p "response_crc_q") next-crc)))))))

(fq468-define-uart-response)

(defmacro fq468-uart-response-theorem (name algebra
                                       &key variables bindings input-bindings outputs enable (hyp 't) concl)
  `(progn
     (make-event
      '(def-svtv-generalized-thm ,algebra
         :svtv fq468-uart-response-edge :svtv-spec fq468-uart-response-spec
         :input-vars () :input-var-bindings ,input-bindings
         :spec-override-vars () :override-vars ,variables
         :override-var-bindings ,bindings :enable ,enable
         :unsigned-byte-hyps t :output-vars ,outputs
         :hyp ,hyp :concl ,concl))
     (make-event
      '(def-svtv-to-fsm-thm ,name :svtv-spec-thmname ,algebra
         :eliminate-override-vars :all :rule-classes nil))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-uart-response-data)
 (make-event
  '(def-svtv-refinement fq468-uart-response-edge fq468-uart-response-data
     :svtv-spec fq468-uart-response-spec :inclusive-overridekeys t
     :fsm g50-candidate-board-fsm))

 (fq468-uart-response-theorem
  fq468-g50-uart-accepted-step-opens-the-result-wait fq468-uart-step-wait-algebra
  :input-bindings ((rst-low 1) (rst-rise 1) (rst-after 1))
  :bindings ((phase 1) (command 1) (command-ready 1) (pending-clear 0))
  :outputs (result-ready next-phase next-clear)
  :concl (and (equal result-ready 0) (equal next-phase 2) (equal next-clear 0)))

 (fq468-uart-response-theorem
  fq468-g50-uart-wait-captures-the-owned-step-reply fq468-uart-capture-reply-algebra
  :variables (result-token)
  :input-bindings ((rst-low 1) (rst-rise 1) (rst-after 1))
  :bindings ((phase 2) (pending-clear 0) (result-valid 1))
  :outputs (result-ready byte-valid next-phase next-index next-kind next-token next-crc next-clear)
  :concl (and (equal result-ready 1) (equal byte-valid 0) (equal next-phase 3)
              (equal next-index 0) (equal next-kind 129) (equal next-token result-token)
              (equal next-crc 0) (equal next-clear 0)))

 (fq468-uart-response-theorem
  fq468-g50-uart-accepted-clear-takes-the-waiting-response-slot fq468-uart-capture-clear-algebra
  :input-bindings ((rst-low 1) (rst-rise 1) (rst-after 1))
  :bindings ((phase 2) (pending-clear 1) (command-ready 1))
  :outputs (next-phase next-index next-kind next-token next-crc next-clear)
  :concl (and (equal next-phase 3) (equal next-index 0) (equal next-kind 130)
              (equal next-token 0) (equal next-crc 0) (equal next-clear 0)))

 (fq468-uart-response-theorem
  fq468-g50-uart-step-reply-crc-is-the-fixed-frame-crc fq468-uart-response-crc-algebra
  :variables (token) :bindings ((kind 129))
  :outputs (cc-seen)
  :enable (fq468-uart-token-crc fq468-uart-crc-byte fq468-uart-crc-bits)
  :concl (equal cc-seen (fq468-uart-token-crc token)))

 (fq468-uart-response-theorem
  fq468-g50-uart-send-offers-the-addressed-byte-until-ready fq468-uart-send-clock-algebra
  :variables (token index crc computed byte-ready)
  :input-bindings ((rst-low 1) (rst-rise 1) (rst-after 1))
  :bindings ((phase 3) (kind 129))
  :hyp (< index 5)
  :outputs (byte-valid result-ready byte next-phase next-index next-kind next-token next-crc)
  :concl (and (equal byte-valid 1) (equal result-ready 0)
              (equal byte (case index (0 90) (1 129) (2 (loghead 8 token)) (3 (logtail 8 token))
                                (otherwise crc)))
              (equal next-token token) (equal next-kind 129)
              (equal next-crc (if (equal index 0) computed crc))
              (equal next-index (if (and (equal byte-ready 1) (< index 4)) (+ 1 index) index))
              (equal next-phase (if (and (equal byte-ready 1) (equal index 4)) 4 3)))))
