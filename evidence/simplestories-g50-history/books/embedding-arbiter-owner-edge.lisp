(in-package "SV")

(include-book "embedding-arbiter-route-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defsvtv$ fq468-model-owner-edge :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low
   :inputs (("core_clk_i" 0) ("reset_n_i" reset :hold t))
   :overrides
   (("u_machine.u_machine.u_private_ddr_arbiter.owner_count_q" count :cond count-test :output count-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.owner_fifo_q" owners :cond owners-test :output owners-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.owner_write_pointer_q" write-ptr :cond wp-test :output write-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.owner_read_pointer_q" read-ptr :cond rp-test :output read-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.layer_req_valid_i" layer :cond layer-test :output layer-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.private_req_valid_o" req-valid :cond qv-test :output req-valid-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.private_req_ready_i" req-ready :cond qr-test :output req-ready-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.private_rsp_valid_i" rsp-valid :cond sv-test :output rsp-valid-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.private_rsp_ready_o" rsp-ready :cond sr-test :output rsp-ready-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.request_transfer" push :cond push-test :output push-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.response_has_owner" pop :cond pop-test :output pop-seen)))
  (:label rising
   :inputs (("core_clk_i" 1))
   :overrides
   (("u_machine.u_machine.u_private_ddr_arbiter.layer_req_valid_i" rise-layer :cond rl-test :output rise-layer-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.request_transfer" rise-push :cond rpush-test :output rise-push-seen)
    ("u_machine.u_machine.u_private_ddr_arbiter.response_has_owner" rise-pop :cond rpop-test :output rise-pop-seen)))
  (:label after
   :inputs (("core_clk_i" 0))
   :outputs
   (("u_machine.u_machine.u_private_ddr_arbiter.owner_count_q" next-count)
    ("u_machine.u_machine.u_private_ddr_arbiter.owner_fifo_q" next-owners)
    ("u_machine.u_machine.u_private_ddr_arbiter.owner_write_pointer_q" next-write)
    ("u_machine.u_machine.u_private_ddr_arbiter.owner_read_pointer_q" next-read)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-model-owner-data)
 (make-event '(def-svtv-refinement fq468-model-owner-edge fq468-model-owner-data
               :svtv-spec fq468-model-owner-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))

 (make-event
  '(def-svtv-generalized-thm fq468-arbiter-owner-push-pop-algebra
    :svtv fq468-model-owner-edge :svtv-spec fq468-model-owner-spec
    :input-vars () :spec-override-vars ()
    :override-vars (count req-valid req-ready rsp-valid rsp-ready)
    :unsigned-byte-hyps t :output-vars (push-seen pop-seen)
    :concl (and (equal push-seen (if (and (equal req-valid 1) (equal req-ready 1)) 1 0))
                (equal pop-seen (if (and (not (equal count 0)) (equal rsp-valid 1) (equal rsp-ready 1)) 1 0)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-model-owner-ring-follows-actual-memory-transfers
    :svtv-spec-thmname fq468-arbiter-owner-push-pop-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-arbiter-owner-state-algebra
    :svtv fq468-model-owner-edge :svtv-spec fq468-model-owner-spec
    :input-vars () :input-var-bindings ((reset 1)) :spec-override-vars ()
    :override-vars (count owners write-ptr read-ptr layer push pop)
    :override-var-bindings ((rise-layer layer) (rise-push push) (rise-pop pop))
    :unsigned-byte-hyps t :output-vars (next-count next-owners next-write next-read)
    :hyp (and (<= count 16) (implies (equal push 1) (< count 16)) (implies (equal pop 1) (< 0 count)))
    :concl (and (equal next-count (+ (- count pop) push))
                (equal next-write (loghead 4 (+ write-ptr push)))
                (equal next-read (loghead 4 (+ read-ptr pop)))
                (equal next-owners
                       (if (equal push 1)
                           (logior (logand owners (lognot (ash 1 write-ptr))) (ash layer write-ptr))
                         owners)))))

 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-model-owner-ring-records-the-accepted-request-owner
    :svtv-spec-thmname fq468-arbiter-owner-state-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-arbiter-owner-reset-algebra
    :svtv fq468-model-owner-edge :svtv-spec fq468-model-owner-spec
    :input-vars () :input-var-bindings ((reset 0)) :spec-override-vars () :override-vars ()
    :unsigned-byte-hyps t :output-vars (next-count next-owners next-write next-read)
    :concl (and (equal next-count 0) (equal next-owners 0) (equal next-write 0) (equal next-read 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-model-owner-ring-starts-empty-on-board-reset
    :svtv-spec-thmname fq468-arbiter-owner-reset-algebra
    :eliminate-override-vars :all :rule-classes nil)))
