(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-write-calendar" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defsvtv$ fq468-kv-guard-write-boundary-ports :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_kv_integrity.live" live :cond live-c :output live-seen)
    ("u_machine.u_kv_integrity.state_q" phase :cond phase-c :output phase-seen)
    ("u_machine.u_kv_integrity.layer_q" layer :cond layer-c :output layer-seen)
    ("u_machine.u_kv_integrity.position_q" position :cond position-c :output position-seen)
    ("u_machine.u_kv_integrity.head_q" head :cond head-c :output head-seen)
    ("u_machine.u_kv_integrity.row_word_q" word :cond word-c :output word-seen)
    ("u_machine.u_kv_integrity.word_q" data :cond data-c :output data-seen))
   :outputs
   (("u_machine.u_boundary.kv_write_req_valid_i" request-valid)
    ("u_machine.u_boundary.kv_write_req_ready_o" request-ready)
    ("u_machine.u_boundary.kv_write_req_layer_i" request-layer)
    ("u_machine.u_boundary.kv_write_req_position_i" request-position)
    ("u_machine.u_boundary.kv_write_req_head_i" request-head)
    ("u_machine.u_boundary.kv_write_req_row_word_i" request-word)
    ("u_machine.u_boundary.kv_write_req_shadow_address_i" request-address)
    ("u_machine.u_boundary.kv_write_req_data_i" request-data)
    ("u_machine.u_boundary.kv_write_cpl_valid_o" completion-valid)
    ("u_machine.u_boundary.kv_write_cpl_ready_i" completion-ready)
    ("u_machine.u_boundary.kv_write_cpl_fault_o" completion-fault)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-kv-guard-write-boundary-data)
 (make-event
  '(def-svtv-refinement fq468-kv-guard-write-boundary-ports fq468-kv-guard-write-boundary-data
     :svtv-spec fq468-kv-guard-write-boundary-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-kv-guard-write-boundary-algebra
     :svtv fq468-kv-guard-write-boundary-ports :svtv-spec fq468-kv-guard-write-boundary-spec
     :input-vars () :spec-override-vars () :override-vars (live phase layer position head word data)
     :unsigned-byte-hyps t
     :output-vars (request-valid request-layer request-position request-head request-word request-address request-data)
     :hyp (and (< layer 6) (< position 2048) (< word 9))
     :enable (fq468-kv-write-shadow-address)
     :concl
     (and (equal request-valid (if (and (equal live 1) (equal phase 1)) 1 0))
          (equal request-layer layer) (equal request-position position)
          (equal request-head head) (equal request-word word)
          (equal request-address (fq468-kv-write-shadow-address layer position head word))
          (equal request-data data))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-guard-presents-the-owned-record-at-the-typed-ddr-boundary
     :svtv-spec-thmname fq468-kv-guard-write-boundary-algebra
     :eliminate-override-vars :all :rule-classes nil)))
