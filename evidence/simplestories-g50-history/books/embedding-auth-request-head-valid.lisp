(in-package "SV")

(include-book "embedding-auth-request-head"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defsvtv$ fq468-auth-request-head-valid :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low
   :inputs (("core_clk_i" 0) ("reset_n_i" reset :hold t))
   :overrides
   (("u_machine.u_auth.fault_o" fault :cond fault-test :output fault-seen)
    ("u_machine.u_auth.read_fire" dispatch :cond dispatch-test :output dispatch-seen)
    ("u_machine.u_auth.head_load" load-head :cond load-test :output load-seen)
    ("u_machine.u_auth.head_valid_q" valid :cond valid-test :output valid-seen))
   :outputs (("u_machine.u_auth.cancel_i" cancel-seen)))
  (:label rise
   :inputs (("core_clk_i" 1))
   :overrides
   (("u_machine.u_auth.fault_o" rise-fault :cond rf-test :output rise-fault-seen)
    ("u_machine.u_auth.read_fire" rise-dispatch :cond rd-test :output rise-dispatch-seen)
    ("u_machine.u_auth.head_load" rise-load :cond rl-test :output rise-load-seen)))
  (:label after
   :inputs (("core_clk_i" 0))
   :outputs (("u_machine.u_auth.head_valid_q" next-valid)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-auth-request-head-valid-data)
 (make-event
  '(def-svtv-refinement fq468-auth-request-head-valid fq468-auth-request-head-valid-data
    :svtv-spec fq468-auth-request-head-valid-spec :inclusive-overridekeys t
    :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-auth-request-head-valid-algebra
    :svtv fq468-auth-request-head-valid :svtv-spec fq468-auth-request-head-valid-spec
    :input-vars () :input-var-bindings ((reset 1)) :spec-override-vars ()
    :override-vars (dispatch load-head valid)
    :override-var-bindings ((fault 0) (rise-fault 0)
                            (rise-dispatch dispatch) (rise-load load-head))
    :unsigned-byte-hyps t :output-vars (cancel-seen next-valid)
    :concl (and (equal cancel-seen 0)
                (equal next-valid (cond ((equal dispatch 1) 0)
                                        ((equal load-head 1) 1)
                                        (t valid))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-request-head-valid-follows-load-and-dispatch
    :svtv-spec-thmname fq468-auth-request-head-valid-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-auth-request-dispatch-needs-head-algebra
    :svtv fq468-auth-request-head-valid :svtv-spec fq468-auth-request-head-valid-spec
    :input-vars () :spec-override-vars () :override-vars ()
    :override-var-bindings ((valid 0))
    :unsigned-byte-hyps t :output-vars (dispatch-seen)
    :concl (equal dispatch-seen 0)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-empty-request-head-cannot-dispatch
    :svtv-spec-thmname fq468-auth-request-dispatch-needs-head-algebra
    :eliminate-override-vars :all :rule-classes nil)))
