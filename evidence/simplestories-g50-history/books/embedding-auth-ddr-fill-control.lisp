(in-package "SV")

(include-book "embedding-auth-ddr-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defsvtv$ fq468-auth-ddr-fill-control :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low
   :inputs (("core_clk_i" 0) ("reset_n_i" reset :hold t))
   :overrides
   (("u_machine.u_auth.model_locked_i" lock :cond lock-test :output lock-seen)
    ("u_machine.u_auth.fault_o" fault :cond fault-test :output fault-seen)
    ("u_machine.u_auth.protocol_error" protocol :cond protocol-test :output protocol-seen)
    ("u_machine.u_auth.dma_state_q" phase :cond phase-test :output phase-seen)
    ("u_machine.u_auth.fill_page_q" page :cond page-test :output page-seen)
    ("u_machine.u_auth.page_words_q" size :cond size-test :output size-seen)
    ("u_machine.u_auth.issued_q" issued :cond issued-test :output issued-seen)
    ("u_machine.u_auth.received_q" received :cond received-test :output received-seen)
    ("u_machine.u_auth.bank_begin_ready" begin-ready :cond begin-ready-test :output begin-ready-seen)
    ("u_machine.u_auth.ddr_request_fire" issue :cond issue-test :output issue-seen)
    ("u_machine.u_auth.ddr_response_fire" receive :cond receive-test :output receive-seen)))
  (:label rise
   :inputs (("core_clk_i" 1))
   :overrides
   (("u_machine.u_auth.fault_o" rise-fault :cond rf-test :output rise-fault-seen)
    ("u_machine.u_auth.protocol_error" rise-protocol :cond rp-test :output rise-protocol-seen)
    ("u_machine.u_auth.ddr_request_fire" rise-issue :cond ri-test :output rise-issue-seen)
    ("u_machine.u_auth.ddr_response_fire" rise-receive :cond rr-test :output rise-receive-seen)
    ("u_machine.u_auth.bank_begin_ready" rise-begin-ready :cond rb-test :output rise-begin-ready-seen)))
  (:label after
   :inputs (("core_clk_i" 0))
   :outputs
   (("u_machine.u_auth.dma_state_q" next-phase)
    ("u_machine.u_auth.fill_page_q" next-page)
    ("u_machine.u_auth.page_words_q" next-size)
    ("u_machine.u_auth.issued_q" next-issued)
    ("u_machine.u_auth.received_q" next-received)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-auth-ddr-fill-control-data)
 (make-event
  '(def-svtv-refinement fq468-auth-ddr-fill-control fq468-auth-ddr-fill-control-data
    :svtv-spec fq468-auth-ddr-fill-control-spec :inclusive-overridekeys t
    :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-auth-ddr-fill-counter-algebra
    :svtv fq468-auth-ddr-fill-control :svtv-spec fq468-auth-ddr-fill-control-spec
    :input-vars () :input-var-bindings ((reset 1)) :spec-override-vars ()
    :override-vars (page size issued received issue receive)
    :override-var-bindings ((lock 1) (phase 4) (fault 0) (protocol 0)
                            (rise-fault 0) (rise-protocol 0)
                            (rise-issue issue) (rise-receive receive))
    :unsigned-byte-hyps t :output-vars (next-phase next-page next-size next-issued next-received)
    :hyp (and (<= received issued) (<= issued size) (<= size 128) (< 0 size)
              (implies (equal issue 1) (< issued size))
              (implies (equal receive 1) (< received issued)))
    :concl (and (equal next-phase (if (and (equal receive 1) (equal (+ 1 received) size)) 0 4))
                (equal next-page page) (equal next-size size)
                (equal next-issued (+ issued issue)) (equal next-received (+ received receive)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-ddr-fill-counters-advance-on-actual-transfers
    :svtv-spec-thmname fq468-auth-ddr-fill-counter-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-auth-ddr-allocation-algebra
    :svtv fq468-auth-ddr-fill-control :svtv-spec fq468-auth-ddr-fill-control-spec
    :input-vars () :input-var-bindings ((reset 1)) :spec-override-vars ()
    :override-vars (page size begin-ready)
    :override-var-bindings ((lock 1) (phase 3) (fault 0) (protocol 0)
                            (rise-fault 0) (rise-protocol 0) (rise-begin-ready begin-ready))
    :unsigned-byte-hyps t :output-vars (next-phase next-page next-size next-issued next-received)
    :hyp (logbitp (loghead 2 page) begin-ready)
    :concl (and (equal next-phase 4) (equal next-page page) (equal next-size size)
                (equal next-issued 0) (equal next-received 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-allocated-ddr-fill-starts-with-empty-counters
    :svtv-spec-thmname fq468-auth-ddr-allocation-algebra
    :eliminate-override-vars :all :rule-classes nil)))
