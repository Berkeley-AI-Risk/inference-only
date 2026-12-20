(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defsvtv$ fq468-kv-ddr-response-fifo-core-ports :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_boundary.response_fifo_i.m_data_q" data :cond data-c :output data-seen)
    ("u_machine.u_boundary.response_fifo_i.m_valid_q" valid :cond valid-c :output valid-seen))
   :outputs
   (("u_machine.u_boundary.rsp_fifo_m_data" packet)
    ("u_machine.u_boundary.rsp_fifo_m_valid" core-valid)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-kv-ddr-response-fifo-core-data)
 (make-event
  '(def-svtv-refinement fq468-kv-ddr-response-fifo-core-ports fq468-kv-ddr-response-fifo-core-data
     :svtv-spec fq468-kv-ddr-response-fifo-core-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-kv-ddr-response-fifo-core-algebra
     :svtv fq468-kv-ddr-response-fifo-core-ports :svtv-spec fq468-kv-ddr-response-fifo-core-spec
     :input-vars () :spec-override-vars () :override-vars (data valid)
     :unsigned-byte-hyps t :output-vars (packet core-valid)
     :concl (and (equal packet data) (equal core-valid valid))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-response-fifo-offer-wires-drive-the-core-boundary
     :svtv-spec-thmname fq468-kv-ddr-response-fifo-core-algebra
     :eliminate-override-vars :all :rule-classes nil)))
