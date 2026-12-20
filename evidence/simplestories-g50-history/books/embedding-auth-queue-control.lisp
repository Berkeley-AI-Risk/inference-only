(in-package "SV")

(include-book "embedding-auth-request-write"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defsvtv$ fq468-auth-queue-control :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low
   :inputs (("core_clk_i" 0) ("reset_n_i" reset :hold t))
   :overrides
   (("u_machine.u_auth.fault_o" fault :cond fault-test :output fault-seen)
    ("u_machine.u_auth.protocol_error" protocol :cond protocol-test :output protocol-seen)
    ("u_machine.u_auth.request_fire" admit :cond admit-test :output admit-seen)
    ("u_machine.u_auth.read_fire" dispatch :cond dispatch-test :output dispatch-seen)
    ("u_machine.u_auth.response_fire" retire :cond retire-test :output retire-seen)
    ("u_machine.u_auth.request_count_q" req-count :cond rc-test :output req-count-seen)
    ("u_machine.u_auth.request_write_q" req-write :cond rw-test :output req-write-seen)
    ("u_machine.u_auth.request_read_q" req-read :cond rr-test :output req-read-seen)
    ("u_machine.u_auth.response_count_q" rsp-count :cond sc-test :output rsp-count-seen)
    ("u_machine.u_auth.response_write_q" rsp-write :cond sw-test :output rsp-write-seen)
    ("u_machine.u_auth.response_read_q" rsp-read :cond sr-test :output rsp-read-seen)))
  (:label rise
   :inputs (("core_clk_i" 1))
   :overrides
   (("u_machine.u_auth.fault_o" rise-fault :cond rf-test :output rise-fault-seen)
    ("u_machine.u_auth.protocol_error" rise-protocol :cond rp-test :output rise-protocol-seen)
    ("u_machine.u_auth.request_fire" rise-admit :cond ra-test :output rise-admit-seen)
    ("u_machine.u_auth.read_fire" rise-dispatch :cond rd-test :output rise-dispatch-seen)
    ("u_machine.u_auth.response_fire" rise-retire :cond rt-test :output rise-retire-seen)))
  (:label after
   :inputs (("core_clk_i" 0))
   :outputs
   (("u_machine.u_auth.request_count_q" next-req-count)
    ("u_machine.u_auth.request_write_q" next-req-write)
    ("u_machine.u_auth.request_read_q" next-req-read)
    ("u_machine.u_auth.response_count_q" next-rsp-count)
    ("u_machine.u_auth.response_write_q" next-rsp-write)
    ("u_machine.u_auth.response_read_q" next-rsp-read)
    ("u_machine.u_auth.head_valid_q" next-head-valid)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-auth-queue-control-data)
 (make-event
  '(def-svtv-refinement fq468-auth-queue-control fq468-auth-queue-control-data
    :svtv-spec fq468-auth-queue-control-spec :inclusive-overridekeys t
    :fsm g50-candidate-board-fsm))

 (make-event
  '(def-svtv-generalized-thm fq468-auth-queue-transfer-algebra
    :svtv fq468-auth-queue-control :svtv-spec fq468-auth-queue-control-spec
    :input-vars () :input-var-bindings ((reset 1)) :spec-override-vars ()
    :override-vars (admit dispatch retire req-count req-write req-read rsp-count rsp-write rsp-read)
    :override-var-bindings ((fault 0) (protocol 0) (rise-fault 0) (rise-protocol 0)
                            (rise-admit admit) (rise-dispatch dispatch) (rise-retire retire))
    :unsigned-byte-hyps t
    :output-vars (next-req-count next-req-write next-req-read next-rsp-count next-rsp-write next-rsp-read)
    :hyp (and (<= req-count 64) (<= rsp-count 32)
              (implies (equal admit 1) (< req-count 64))
              (implies (equal dispatch 1) (and (< 0 req-count) (< rsp-count 32)))
              (implies (equal retire 1) (< 0 rsp-count)))
    :concl (and (equal next-req-count (+ (- req-count dispatch) admit))
                (equal next-req-write (loghead 6 (+ req-write admit)))
                (equal next-req-read (loghead 6 (+ req-read dispatch)))
                (equal next-rsp-count (+ (- rsp-count retire) dispatch))
                (equal next-rsp-write (loghead 5 (+ rsp-write dispatch)))
                (equal next-rsp-read (loghead 5 (+ rsp-read retire))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-auth-service-transfers-advance-both-physical-queues
    :svtv-spec-thmname fq468-auth-queue-transfer-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-auth-queue-reset-algebra
    :svtv fq468-auth-queue-control :svtv-spec fq468-auth-queue-control-spec
    :input-vars () :input-var-bindings ((reset 0)) :spec-override-vars ()
    :override-vars () :unsigned-byte-hyps t
    :output-vars (next-req-count next-req-write next-req-read
                  next-rsp-count next-rsp-write next-rsp-read next-head-valid)
    :concl (and (equal next-req-count 0) (equal next-req-write 0) (equal next-req-read 0)
                (equal next-rsp-count 0) (equal next-rsp-write 0) (equal next-rsp-read 0)
                (equal next-head-valid 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-auth-service-reset-clears-the-queues-and-request-head-valid
    :svtv-spec-thmname fq468-auth-queue-reset-algebra
    :eliminate-override-vars :all :rule-classes nil)))
