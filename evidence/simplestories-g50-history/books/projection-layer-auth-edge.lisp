(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

; Observe the physical layer queues and the shared authentication handshake on
; the same clock, including the arbiter's terminal drain path.
(defsvtv$ fq468-layer-auth-edge :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_machine.clear_i" clear :cond clear-c :output clear-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.terminal_now" terminal :cond term-c :output term-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.model_locked_i" locked :cond lock-c :output lock-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.owner_count_q" owners :cond owners-c :output owners-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.owner_read_pointer_q" head :cond head-c :output head-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.owner_fifo_q" owners-bits :cond bits-c :output bits-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.shell_req_valid_i" shell :cond shell-c :output shell-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.shell_req_index_i" shell-word :cond sw-c :output sw-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.shell_rsp_ready_i" shell-ready :cond sr-c :output sr-seen)
    ("u_machine.u_machine.u_layer_model_request_queue.count_q" requests :cond req-c :output req-seen)
    ("u_machine.u_machine.u_layer_model_request_queue.out_addr_o" layer-word :cond lw-c :output lw-seen)
    ("u_machine.u_machine.u_layer_model_response_queue.count_q" responses :cond rsp-c :output rsp-seen)
    ("u_machine.u_auth.request_ready_o" service-ready :cond ready-c :output ready-seen)
    ("u_machine.u_auth.response_valid_o" service-valid :cond valid-c :output valid-seen)
    ("u_machine.u_auth.response_data_o" service-word :cond word-c :output word-seen)
    ("u_machine.model_rsp_fault" service-fault :cond fault-c :output fault-seen))
   :outputs
   (("u_machine.u_auth.request_fire" admit)
    ("u_machine.u_auth.request_word_i" admitted-address)
    ("u_machine.u_auth.response_fire" retire)
    ("u_machine.u_machine.u_private_ddr_arbiter.request_transfer" owner-push)
    ("u_machine.u_machine.u_private_ddr_arbiter.layer_req_valid_i" layer-selected)
    ("u_machine.u_machine.u_layer_model_request_queue.pop" request-pop)
    ("u_machine.u_machine.u_layer_model_response_queue.push" response-push)
    ("u_machine.u_machine.u_layer_model_response_queue.in_write_i" incoming-fault)
    ("u_machine.u_machine.u_layer_model_response_queue.in_data_i" incoming-word)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-layer-auth-edge-data)
 (make-event
  '(def-svtv-refinement fq468-layer-auth-edge fq468-layer-auth-edge-data
     :svtv-spec fq468-layer-auth-edge-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-layer-auth-request-algebra
     :svtv fq468-layer-auth-edge :svtv-spec fq468-layer-auth-edge-spec
     :input-vars () :spec-override-vars ()
     :override-vars (clear terminal locked owners shell shell-word requests layer-word service-ready)
     :unsigned-byte-hyps t :output-vars (admit owner-push layer-selected request-pop admitted-address)
     :hyp (<= requests 2)
     :concl (and (equal owner-push admit)
                 (equal request-pop (if (and (equal admit 1) (equal layer-selected 1)) 1 0))
                 (implies (equal request-pop 1) (equal admitted-address layer-word)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-authenticated-layer-admission-is-the-actual-request-pop
     :svtv-spec-thmname fq468-layer-auth-request-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-layer-auth-response-algebra
     :svtv fq468-layer-auth-edge :svtv-spec fq468-layer-auth-edge-spec
     :input-vars () :spec-override-vars ()
     :override-vars (terminal owners head owners-bits shell-ready responses service-valid service-word service-fault)
     :unsigned-byte-hyps t :output-vars (retire response-push incoming-fault incoming-word)
     :hyp (<= responses 2)
     :concl (and (equal response-push
                         (if (and (equal retire 1) (equal terminal 0) (< 0 owners)
                                  (logbitp head owners-bits))
                             1 0))
                 (implies (equal response-push 1)
                          (and (equal incoming-fault service-fault)
                               (equal incoming-word service-word))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-layer-response-push-selects-the-authenticated-retirement
     :svtv-spec-thmname fq468-layer-auth-response-algebra
     :eliminate-override-vars :all :rule-classes nil)))
