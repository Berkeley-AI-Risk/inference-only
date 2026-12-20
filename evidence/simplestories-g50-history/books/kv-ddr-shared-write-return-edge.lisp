(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defsvtv$ fq468-kv-ddr-shared-write-return-ports :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low :inputs (("app_clk_i" 0))
   :overrides
   (("u_machine.app_runtime_reset_n" reset-low :cond reset-l-c :output reset-low-seen)
    ("u_machine.u_shared.fault_o" front-fault-low :cond front-l-c :output front-fault-low-seen)
    ("u_machine.u_shared.u_backend.fault_o" back-fault-low :cond back-l-c :output back-fault-low-seen)
    ("u_machine.kv_write_pending_q" pending :cond pending-c :output pending-seen)
    ("u_machine.u_shared.kv_return_valid_q" front-valid :cond front-valid-c :output front-valid-seen)
    ("u_machine.u_shared.u_backend.kv_response_q" back-valid :cond back-valid-c :output back-valid-seen))
   :outputs
   (("u_machine.u_shared.backend_kv_valid" backend-offers)
    ("u_machine.u_shared.backend_kv_ready" frontend-ready)
    ("u_machine.shared_kv_rsp_valid" old-reply)))
  (:label rise :inputs (("app_clk_i" 1))
   :overrides
   (("u_machine.app_runtime_reset_n" reset-rise :cond reset-r-c :output reset-rise-seen)
    ("u_machine.u_shared.fault_o" front-fault-rise :cond front-r-c :output front-fault-rise-seen)
    ("u_machine.u_shared.u_backend.fault_o" back-fault-rise :cond back-r-c :output back-fault-rise-seen)
    ("u_machine.u_shared.backend_kv_valid" backend-offers-rise :cond backend-v-r-c :output backend-offers-rise-seen)
    ("u_machine.u_shared.backend_kv_ready" frontend-ready-rise :cond frontend-r-r-c :output frontend-ready-rise-seen)
    ("u_machine.u_shared.u_backend.kv_response_q" back-rise :cond back-valid-r-c :output back-valid-rise-seen)))
  (:label after :inputs (("app_clk_i" 0))
   :overrides
   (("u_machine.app_runtime_reset_n" reset-after :cond reset-a-c :output reset-after-seen)
    ("u_machine.u_shared.fault_o" front-fault-after :cond front-a-c :output front-fault-after-seen)
    ("u_machine.private_kv_req_write_o" writing :cond write-c :output writing-seen))
   :outputs
   (("u_machine.kv_write_pending_q" next-pending)
    ("u_machine.u_shared.kv_return_valid_q" next-front-valid)
    ("u_machine.shared_kv_rsp_valid" next-reply)
    ("u_machine.private_kv_req_ready_i" typed-ready)
    ("u_machine.private_kv_rsp_valid_i" typed-reply)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-kv-ddr-shared-write-return-data)
 (make-event
  '(def-svtv-refinement fq468-kv-ddr-shared-write-return-ports fq468-kv-ddr-shared-write-return-data
     :svtv-spec fq468-kv-ddr-shared-write-return-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-kv-ddr-shared-write-return-algebra
     :svtv fq468-kv-ddr-shared-write-return-ports :svtv-spec fq468-kv-ddr-shared-write-return-spec
     :input-vars () :spec-override-vars () :override-vars ()
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                             (front-fault-low 0) (front-fault-rise 0) (front-fault-after 0)
                             (back-fault-low 0) (back-fault-rise 0)
                             (pending 1) (front-valid 0) (back-valid 1) (back-rise 1)
                             (backend-offers-rise 1) (frontend-ready-rise 1)
                             (writing 1))
     :unsigned-byte-hyps t
     :output-vars (backend-offers frontend-ready old-reply next-pending next-front-valid
                   next-reply typed-ready typed-reply)
     :concl (and (equal backend-offers 1) (equal frontend-ready 1) (equal old-reply 0)
                 (equal next-pending 1) (equal next-front-valid 1) (equal next-reply 1)
                 (equal typed-ready 1) (equal typed-reply 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-shared-write-return-enables-the-typed-acknowledgment
     :svtv-spec-thmname fq468-kv-ddr-shared-write-return-algebra
     :eliminate-override-vars :all :rule-classes nil)))
