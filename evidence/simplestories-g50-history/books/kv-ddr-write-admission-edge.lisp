(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defund fq468-kv-ddr-write-packet (epoch layer position head word address data)
  (logapp 256 data
          (logapp 19 address
                  (logapp 4 word
                          (logapp 2 head
                                  (logapp 12 position
                                          (logapp 3 layer (logapp 19 0 (logapp 1 epoch 1)))))))))

(defsvtv$ fq468-kv-ddr-write-admission-ports :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_boundary.source_admission_open" open :cond open-c :output open-seen)
    ("u_machine.u_boundary.request_fifo_i.s_ready_o" fifo-ready :cond fifo-ready-c :output fifo-ready-seen)
    ("u_machine.u_boundary.kv_write_req_valid_i" write-valid :cond write-valid-c :output write-valid-seen)
    ("u_machine.u_boundary.kv_read_req_valid_i" read-valid :cond read-valid-c :output read-valid-seen)
    ("u_machine.u_boundary.core_epoch_q" epoch :cond epoch-c :output epoch-seen)
    ("u_machine.u_boundary.kv_write_req_layer_i" layer :cond layer-c :output layer-seen)
    ("u_machine.u_boundary.kv_write_req_position_i" position :cond position-c :output position-seen)
    ("u_machine.u_boundary.kv_write_req_head_i" head :cond head-c :output head-seen)
    ("u_machine.u_boundary.kv_write_req_row_word_i" word :cond word-c :output word-seen)
    ("u_machine.u_boundary.kv_write_req_shadow_address_i" address :cond address-c :output address-seen)
    ("u_machine.u_boundary.kv_write_req_data_i" data :cond data-c :output data-seen))
   :outputs
   (("u_machine.u_boundary.kv_write_req_ready_o" write-ready)
    ("u_machine.u_boundary.request_take" request-take)
    ("u_machine.u_boundary.request_fifo_i.s_valid_i" fifo-valid)
    ("u_machine.u_boundary.request_fifo_i.s_data_i" fifo-data)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-kv-ddr-write-admission-data)
 (make-event
  '(def-svtv-refinement fq468-kv-ddr-write-admission-ports fq468-kv-ddr-write-admission-data
     :svtv-spec fq468-kv-ddr-write-admission-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-kv-ddr-write-admission-algebra
     :svtv fq468-kv-ddr-write-admission-ports :svtv-spec fq468-kv-ddr-write-admission-spec
     :input-vars () :spec-override-vars ()
     :override-vars (open fifo-ready write-valid read-valid epoch layer position head word address data)
     :unsigned-byte-hyps t :output-vars (write-ready request-take fifo-valid fifo-data)
     :hyp (equal write-valid 1)
     :enable (fq468-kv-ddr-write-packet)
     :concl
     (let ((admit (and (equal open 1) (equal read-valid 0))))
       (and (equal write-ready (if (and admit (equal fifo-ready 1)) 1 0))
            (equal request-take write-ready)
            (equal fifo-valid (if admit 1 0))
            (equal fifo-data (fq468-kv-ddr-write-packet epoch layer position head word address data))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-boundary-admits-the-exact-typed-write-packet-to-its-cdc-source
     :svtv-spec-thmname fq468-kv-ddr-write-admission-algebra
     :eliminate-override-vars :all :rule-classes nil)))
