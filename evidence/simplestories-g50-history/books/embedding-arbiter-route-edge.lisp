(in-package "SV")

(include-book "embedding-request-queue-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-response-queue-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defsvtv$ fq468-model-arbiter-edge :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label sample
   :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_machine.u_private_ddr_arbiter.terminal_now" terminal :cond terminal-test :output terminal-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.model_locked_i" lock :cond lock-test :output lock-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.owner_count_q" count :cond count-test :output count-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.owner_read_pointer_q" read-ptr :cond read-ptr-test :output read-ptr-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.owner_fifo_q" owners :cond owners-test :output owners-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.shell_req_valid_i" shell-request :cond sr-test :output shell-request-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.layer_req_valid_i" layer-request :cond lr-test :output layer-request-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.shell_req_index_i" shell-address :cond sa-test :output shell-address-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.layer_req_index_i" layer-address :cond la-test :output layer-address-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.private_req_ready_i" private-ready :cond pr-test :output private-ready-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.private_rsp_valid_i" response :cond rsp-test :output response-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.shell_rsp_ready_i" shell-ready :cond srd-test :output shell-ready-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.layer_rsp_ready_i" layer-ready :cond lrd-test :output layer-ready-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.private_rsp_fault_i" fault :cond fault-test :output fault-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.private_rsp_data_i" payload :cond payload-test :output payload-seen))
   :outputs
   (("u_machine.u_machine.u_private_ddr_arbiter.private_req_valid_o" private-request)
    ("u_machine.u_machine.u_private_ddr_arbiter.private_req_index_o" private-address)
    ("u_machine.u_machine.u_private_ddr_arbiter.shell_req_ready_o" shell-request-ready)
    ("u_machine.u_machine.u_private_ddr_arbiter.layer_req_ready_o" layer-request-ready)
    ("u_machine.u_machine.u_private_ddr_arbiter.private_rsp_ready_o" response-ready)
    ("u_machine.u_machine.u_private_ddr_arbiter.shell_rsp_valid_o" shell-response)
    ("u_machine.u_machine.u_private_ddr_arbiter.layer_rsp_valid_o" layer-response)
    ("u_machine.u_machine.u_private_ddr_arbiter.shell_rsp_fault_o" shell-fault)
    ("u_machine.u_machine.u_private_ddr_arbiter.private_rsp_data_i" private-data)
    ("u_machine.u_machine.u_private_ddr_arbiter.shell_rsp_data_o" shell-data)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-model-arbiter-data)
 (make-event '(def-svtv-refinement fq468-model-arbiter-edge fq468-model-arbiter-data
               :svtv-spec fq468-model-arbiter-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))

 (make-event
  '(def-svtv-generalized-thm fq468-arbiter-forwards-single-model-request-algebra
    :svtv fq468-model-arbiter-edge :svtv-spec fq468-model-arbiter-spec
    :input-vars () :spec-override-vars ()
    :override-vars (count shell-request layer-request shell-address layer-address private-ready)
    :override-var-bindings ((terminal 0) (lock 1))
    :unsigned-byte-hyps t
    :output-vars (private-request private-address shell-request-ready layer-request-ready)
    :hyp (and (< count 16) (not (equal shell-request layer-request))
              (< (if (equal shell-request 1) shell-address layer-address) 219382))
    :concl (and (equal private-request 1)
                (equal private-address (if (equal shell-request 1) shell-address layer-address))
                (equal shell-request-ready (if (equal shell-request 1) private-ready 0))
                (equal layer-request-ready (if (equal layer-request 1) private-ready 0)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-single-model-request-keeps-the-selected-owner-address
    :svtv-spec-thmname fq468-arbiter-forwards-single-model-request-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-arbiter-uses-head-owner-algebra
    :svtv fq468-model-arbiter-edge :svtv-spec fq468-model-arbiter-spec
    :input-vars () :spec-override-vars ()
    :override-vars (count read-ptr owners response shell-ready layer-ready fault payload)
    :override-var-bindings ((terminal 0))
    :unsigned-byte-hyps t
    :output-vars (response-ready shell-response layer-response shell-fault shell-data)
    :hyp (< 0 count)
    :concl (if (logbitp read-ptr owners)
               (and (equal response-ready layer-ready)
                    (equal layer-response response) (equal shell-response 0)
                    (equal shell-fault 0))
             (and (equal response-ready shell-ready)
                  (equal shell-response response) (equal layer-response 0)
                  (equal shell-fault (if (equal response 1) fault 0))
                  (equal shell-data payload)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-model-response-routes-by-the-saved-head-owner
    :svtv-spec-thmname fq468-arbiter-uses-head-owner-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-arbiter-terminal-discards-response-algebra
    :svtv fq468-model-arbiter-edge :svtv-spec fq468-model-arbiter-spec
    :input-vars () :spec-override-vars () :override-vars ()
    :override-var-bindings ((terminal 1))
    :unsigned-byte-hyps t
    :output-vars (private-request shell-request-ready layer-request-ready
                  response-ready shell-response layer-response)
    :concl (and (equal private-request 0) (equal shell-request-ready 0) (equal layer-request-ready 0)
                (equal response-ready 1) (equal shell-response 0) (equal layer-response 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-terminal-model-response-drains-without-child-acceptance
    :svtv-spec-thmname fq468-arbiter-terminal-discards-response-algebra
    :eliminate-override-vars :all :rule-classes nil)))

(defthm fq468-g50-arbiter-and-shell-queue-pin-aliases
  (let ((arbiter (fq468-model-arbiter-edge-fsm-output-map))
        (request (fq468-req-queue-edge-fsm-output-map))
        (response (fq468-rsp-queue-edge-fsm-output-map)))
    (and (equal (cadr (hons-get 'address-out request)) (cadr (hons-get 'shell-address-seen arbiter)))
         (equal (cadr (hons-get 'valid-seen response)) (cadr (hons-get 'shell-response arbiter)))
         (equal (cadr (hons-get 'fault-seen response)) (cadr (hons-get 'shell-fault arbiter)))
         (equal (cadr (hons-get 'word-seen response)) (cadr (hons-get 'shell-data arbiter)))
         (equal (cadr (hons-get 'in-ready response)) (cadr (hons-get 'shell-ready-seen arbiter)))))
  :hints (("Goal" :in-theory (enable fq468-model-arbiter-edge-fsm-output-map
                                    fq468-req-queue-edge-fsm-output-map fq468-rsp-queue-edge-fsm-output-map)))
  :rule-classes nil)
