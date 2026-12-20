(in-package "SV")

(include-book "embedding-group-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

; Observe the queue ports as well as the reader ports. The queue and arbiter
; history is needed to transport these transactions to and from external DDR.
(defsvtv$ fq468-embedding-memory-edge :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label sample
   :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_machine.u_token_shell.ddr_owner_q" owner :cond owner-test :output owner-seen)
    ("u_machine.u_machine.u_token_shell.embed_req_valid"
     req-valid :cond req-valid-test :output req-valid-seen)
    ("u_machine.u_machine.u_token_shell.embed_req_index"
     req-address :cond req-address-test :output req-address-seen)
    ("u_machine.u_machine.u_token_shell.embed_rsp_ready"
     rsp-ready :cond rsp-ready-test :output rsp-ready-seen)
    ("u_machine.u_machine.u_shell_model_request_queue.in_ready_o"
     queue-ready :cond queue-ready-test :output queue-ready-seen)
    ("u_machine.u_machine.u_shell_model_response_queue.out_valid_o"
     queue-valid :cond queue-valid-test :output queue-valid-seen))
   :outputs
   (("u_machine.u_machine.u_shell_model_request_queue.in_valid_i" queue-req-valid)
    ("u_machine.u_machine.u_shell_model_request_queue.in_addr_i" queue-req-address)
    ("u_machine.u_machine.u_shell_model_request_queue.in_write_i" queue-req-write)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.private_word_req_ready_i"
     reader-req-ready)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.private_word_rsp_valid_i"
     reader-rsp-valid)
    ("u_machine.u_machine.u_shell_model_response_queue.out_ready_i" queue-rsp-ready)
    ("u_machine.u_machine.u_shell_model_response_queue.out_data_o" queue-data)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.private_word_rsp_data_i"
     reader-data)
    ("u_machine.u_machine.u_shell_model_response_queue.out_write_o" queue-fault)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.private_word_rsp_fault_i"
     reader-fault)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-embedding-memory-data)
 (make-event '(def-svtv-refinement fq468-embedding-memory-edge fq468-embedding-memory-data
              :svtv-spec fq468-embedding-memory-spec :inclusive-overridekeys t
              :fsm g50-candidate-board-fsm))

 (make-event
  '(def-svtv-generalized-thm fq468-embedding-takes-memory-ownership-algebra
    :svtv fq468-step-replay-edge :svtv-spec fq468-step-replay-spec
    :input-vars () :spec-override-vars () :override-vars ()
    :override-var-bindings ((phase 2) (embed-valid 1) (embed-ready 1) (owner 0)
                            (reset 1) (rise-reset 1) (after-reset 1) (clear 0) (fail 0)
                            (lock 1) (upstream 0) (child-fault 0) (lock-fault 0)
                            (watchdog 0) (public-fault 0) (private-fault 0))
    :unsigned-byte-hyps t :output-vars (next-phase next-owner next-fail)
    :concl (and (equal next-phase 3) (equal next-owner 1) (equal next-fail 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-accepted-embedding-start-takes-memory-ownership
    :svtv-spec-thmname fq468-embedding-takes-memory-ownership-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-embedding-retains-ownership-during-capture-algebra
    :svtv fq468-step-replay-edge :svtv-spec fq468-step-replay-spec
    :input-vars () :spec-override-vars () :override-vars ()
    :override-var-bindings ((phase 3) (owner 1)
                            (reset 1) (rise-reset 1) (after-reset 1) (clear 0))
    :unsigned-byte-hyps t :output-vars (next-owner)
    :concl (equal next-owner 1)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-embedding-capture-retains-memory-ownership
    :svtv-spec-thmname fq468-embedding-retains-ownership-during-capture-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-embedding-memory-routes-by-owner-algebra
    :svtv fq468-embedding-memory-edge :svtv-spec fq468-embedding-memory-spec
    :input-vars () :spec-override-vars ()
    :override-vars (owner req-valid req-address rsp-ready queue-ready queue-valid)
    :unsigned-byte-hyps t
    :output-vars (queue-req-valid queue-req-address queue-req-write
                  reader-req-ready reader-rsp-valid queue-rsp-ready)
    :concl (and (equal queue-req-write 0)
                (equal queue-req-valid (if (equal owner 1) req-valid 0))
                (equal queue-req-address (if (equal owner 1) req-address 0))
                (equal reader-req-ready (if (equal owner 1) queue-ready 0))
                (equal reader-rsp-valid (if (equal owner 1) queue-valid 0))
                (equal queue-rsp-ready (if (equal owner 1) rsp-ready 0)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-embedding-owner-routes-the-actual-memory-handshakes
    :svtv-spec-thmname fq468-embedding-memory-routes-by-owner-algebra
    :eliminate-override-vars :all :rule-classes nil)))

(defthm fq468-g50-embedding-and-model-queues-observe-the-same-physical-pins
  (let ((memory (fq468-embedding-memory-edge-fsm-output-map))
        (reader (fq468-embedding-group-edge-fsm-output-map)))
    (and (equal (cadr (hons-get 'queue-data memory)) (cadr (hons-get 'reader-data memory)))
         (equal (cadr (hons-get 'queue-fault memory)) (cadr (hons-get 'reader-fault memory)))
         (equal (cadr (hons-get 'req-valid-seen memory)) (cadr (hons-get 'req-valid reader)))
         (equal (cadr (hons-get 'req-address-seen memory)) (cadr (hons-get 'req-address reader)))))
  :hints (("Goal" :in-theory (enable fq468-embedding-memory-edge-fsm-output-map
                                    fq468-embedding-group-edge-fsm-output-map)))
  :rule-classes nil)
