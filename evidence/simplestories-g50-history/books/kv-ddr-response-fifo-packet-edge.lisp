(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defund fq468-kv-ddr-response-packet (kind epoch fault data)
  (logapp 256 data (logapp 1 fault (logapp 1 epoch (loghead 2 kind)))))

(defsvtv$ fq468-kv-ddr-response-fifo-source-packet-ports :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low :inputs (("app_clk_i" 0))
   :overrides
   (("u_machine.u_boundary.app_rsp_valid" valid :cond valid-c :output valid-seen)
    ("u_machine.u_boundary.app_rsp_kind" kind :cond kind-c :output kind-seen)
    ("u_machine.u_boundary.app_rsp_epoch" epoch :cond epoch-c :output epoch-seen)
    ("u_machine.u_boundary.app_rsp_fault" fault :cond fault-c :output fault-seen)
    ("u_machine.u_boundary.app_rsp_data" data :cond data-c :output data-seen)
    ("u_machine.u_boundary.rsp_fifo_s_ready" ready :cond ready-c :output ready-seen))
   :outputs
   (("u_machine.u_boundary.rsp_fifo_s_valid" fifo-valid)
    ("u_machine.u_boundary.rsp_fifo_s_data" packet)
    ("u_machine.u_boundary.response_fifo_i.source_push" push)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-kv-ddr-response-fifo-source-packet-data)
 (make-event
  '(def-svtv-refinement fq468-kv-ddr-response-fifo-source-packet-ports
     fq468-kv-ddr-response-fifo-source-packet-data
     :svtv-spec fq468-kv-ddr-response-fifo-source-packet-spec
     :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-kv-ddr-response-fifo-source-packet-algebra
     :svtv fq468-kv-ddr-response-fifo-source-packet-ports
     :svtv-spec fq468-kv-ddr-response-fifo-source-packet-spec
     :input-vars () :spec-override-vars () :override-vars (valid kind epoch fault data ready)
     :unsigned-byte-hyps t :output-vars (fifo-valid packet push)
     :enable (fq468-kv-ddr-response-packet)
     :concl (and (equal fifo-valid valid)
                 (equal packet (fq468-kv-ddr-response-packet kind epoch fault data))
                 (equal push (if (and (equal valid 1) (equal ready 1)) 1 0)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-app-packs-its-typed-reply-for-the-response-fifo
     :svtv-spec-thmname fq468-kv-ddr-response-fifo-source-packet-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (defsvtv$ fq468-kv-ddr-response-fifo-core-packet-ports :design *g50-board-design*
  :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
  :stages
  ((:label low :inputs (("core_clk_i" 0))
    :overrides
    (("u_machine.u_boundary.rsp_fifo_m_valid" valid :cond valid-c :output valid-seen)
     ("u_machine.u_boundary.rsp_fifo_m_data" packet :cond packet-c :output packet-seen)
     ("u_machine.u_boundary.core_epoch_q" current-epoch :cond epoch-c :output current-epoch-seen)
     ("u_machine.u_boundary.core_terminal" terminal :cond terminal-c :output terminal-seen)
     ("u_machine.u_boundary.core_clear_active" clear :cond clear-c :output clear-seen)
     ("u_machine.u_boundary.core_clear_pending_q" pending :cond pending-c :output pending-seen)
     ("u_machine.u_boundary.kv_write_cpl_ready_i" ready :cond ready-c :output ready-seen))
    :outputs
    (("u_machine.u_boundary.kv_write_cpl_valid_o" write-valid)
     ("u_machine.u_boundary.kv_write_cpl_fault_o" write-fault)
     ("u_machine.u_boundary.kv_read_rsp_valid_o" read-valid)
     ("u_machine.u_boundary.model_rsp_valid_o" model-valid)
     ("u_machine.u_boundary.rsp_fifo_m_ready" fifo-ready)
     ("u_machine.u_boundary.response_take" take)))))
 (def-svtv-data-export fq468-kv-ddr-response-fifo-core-packet-data)
 (make-event
  '(def-svtv-refinement fq468-kv-ddr-response-fifo-core-packet-ports
     fq468-kv-ddr-response-fifo-core-packet-data
     :svtv-spec fq468-kv-ddr-response-fifo-core-packet-spec
     :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-kv-ddr-response-fifo-core-packet-algebra
     :svtv fq468-kv-ddr-response-fifo-core-packet-ports
     :svtv-spec fq468-kv-ddr-response-fifo-core-packet-spec
     :input-vars () :spec-override-vars ()
     :override-vars (valid packet current-epoch terminal clear pending ready)
     :unsigned-byte-hyps t :output-vars (write-valid write-fault read-valid model-valid fifo-ready take)
     :hyp (equal (loghead 2 (logtail 258 packet)) 1)
     :concl (and (equal write-valid valid)
                 (equal write-fault (if (and (equal valid 1)
                                             (or (equal (loghead 1 (logtail 256 packet)) 1)
                                                 (not (equal (loghead 1 (logtail 257 packet)) current-epoch))
                                                 (equal terminal 1) (equal clear 1) (equal pending 1)))
                                        1 0))
                 (equal read-valid 0) (equal model-valid 0)
                 (equal fifo-ready ready)
                 (equal take (if (and (equal valid 1) (equal ready 1)) 1 0)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-core-routes-the-write-reply-and-checks-its-epoch
     :svtv-spec-thmname fq468-kv-ddr-response-fifo-core-packet-algebra
     :eliminate-override-vars :all :rule-classes nil)))
