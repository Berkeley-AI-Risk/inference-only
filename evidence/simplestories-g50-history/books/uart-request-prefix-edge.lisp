(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-uart-frame" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (defattach fgl::fgl-satlink-config hc-checked-solver))
(value-triple (acl2::tshell-ensure))

(defund fq468-uart-request-prefix-step (phase pending result valid byte index crc opcode low high)
  (if (and (equal valid 1)
           (or (equal phase 0)
               (and (equal phase 2) (equal pending 0) (equal result 0))))
      (case index
        (0 (if (equal byte 165)
               (list 1 (fq468-uart-crc-byte 0 byte) opcode low high)
             (list 0 crc opcode low high)))
        (1 (list 2 (fq468-uart-crc-byte crc byte) byte low high))
        (2 (list 3 (fq468-uart-crc-byte crc byte) opcode byte high))
        (3 (list 4 (fq468-uart-crc-byte crc byte) opcode low byte))
        (otherwise (list 0 crc opcode low high)))
    (list index crc opcode low high)))

(defsvtv$ fq468-uart-request-prefix-ports :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low :inputs (("core_clk_i" 0) ("reset_n_i" rst-low))
   :overrides (("u_fixed_uart.state_q" phase :cond phase-c :output phase-seen)
               ("u_fixed_uart.clear_pending_q" pending :cond pending-c :output pending-seen)
               ("u_fixed_uart.out_valid_i" result :cond result-c :output result-seen)
               ("u_fixed_uart.rx_valid" valid :cond valid-c :output valid-seen)
               ("u_fixed_uart.rx_byte" byte :cond byte-c :output byte-seen)
               ("u_fixed_uart.request_index_q" index :cond index-c :output index-seen)
               ("u_fixed_uart.request_crc_q" crc :cond crc-c :output crc-seen)
               ("u_fixed_uart.request_opcode_q" opcode :cond opcode-c :output opcode-seen)
               ("u_fixed_uart.request_token_low_q" low :cond low-c :output low-seen)
               ("u_fixed_uart.request_token_high_q" high :cond high-c :output high-seen)))
  (:label rise :inputs (("core_clk_i" 1) ("reset_n_i" rst-rise)))
  (:label after :inputs (("core_clk_i" 0) ("reset_n_i" rst-after))
   :outputs (("u_fixed_uart.request_index_q" next-index)
             ("u_fixed_uart.request_crc_q" next-crc)
             ("u_fixed_uart.request_opcode_q" next-opcode)
             ("u_fixed_uart.request_token_low_q" next-low)
             ("u_fixed_uart.request_token_high_q" next-high)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-uart-request-prefix-data)
 (make-event
  '(def-svtv-refinement fq468-uart-request-prefix-ports fq468-uart-request-prefix-data
     :svtv-spec fq468-uart-request-prefix-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-uart-request-prefix-algebra
     :svtv fq468-uart-request-prefix-ports :svtv-spec fq468-uart-request-prefix-spec
     :input-vars () :spec-override-vars ()
     :override-vars (phase pending result valid byte index crc opcode low high)
     :input-var-bindings ((rst-low 1) (rst-rise 1) (rst-after 1))
     :unsigned-byte-hyps t :output-vars (next-index next-crc next-opcode next-low next-high)
     :enable (fq468-uart-request-prefix-step fq468-uart-crc-byte fq468-uart-crc-bits)
     :concl (equal (list next-index next-crc next-opcode next-low next-high)
                   (fq468-uart-request-prefix-step phase pending result valid byte index crc opcode low high))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-uart-bridge-accumulates-the-request-bytes-and-crc
     :svtv-spec-thmname fq468-uart-request-prefix-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-uart-request-prefix-reset-algebra
     :svtv fq468-uart-request-prefix-ports :svtv-spec fq468-uart-request-prefix-spec
     :input-vars () :spec-override-vars () :override-vars ()
     :input-var-bindings ((rst-low 0) (rst-rise 0) (rst-after 0))
     :unsigned-byte-hyps t :output-vars (next-index next-crc next-opcode next-low next-high)
     :concl (equal (list next-index next-crc next-opcode next-low next-high) '(0 0 0 0 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-uart-bridge-reset-empties-the-request-prefix
     :svtv-spec-thmname fq468-uart-request-prefix-reset-algebra
     :eliminate-override-vars :all :rule-classes nil)))
