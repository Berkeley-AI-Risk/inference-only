(in-package "SV")

(include-book "embedding-auth-metadata-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defsvtv$ fq468-auth-metadata-retention :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low
   :inputs (("core_clk_i" 0) ("reset_n_i" reset :hold t))
   :overrides
   (("u_machine.u_auth.model_locked_i" lock :cond lock-test :output lock-seen)
    ("u_machine.u_auth.fault_o" fault :cond fault-test :output fault-seen)
    ("u_machine.u_auth.head_valid_q" head-valid :cond hv-test :output head-valid-seen)
    ("u_machine.u_auth.head_word" head :cond head-test :output head-seen)
    ("u_machine.u_auth.response_count_q" pending :cond pending-test :output pending-seen)
    ("u_machine.u_auth.response_source" source :cond source-test :output source-seen)
    ("u_machine.u_auth.response_ready_i" ready :cond ready-test :output ready-seen)
    ("u_machine.u_auth.metadata_read" load-metadata :cond load-test :output load-metadata-seen)
    ("u_machine.u_auth.g_metadata.valid_q" valid :cond valid-test :output valid-seen)
    ("u_machine.u_auth.g_metadata.data_q" data :cond data-test :output data-seen)))
  (:label rise :inputs (("core_clk_i" 1))
   :overrides
   (("u_machine.u_auth.fault_o" rise-fault :cond rf-test :output rise-fault-seen)))
  (:label after
   :inputs (("core_clk_i" 0))
   :outputs
   (("u_machine.u_auth.g_metadata.valid_q" next-valid)
    ("u_machine.u_auth.g_metadata.data_q" next-data)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-auth-metadata-retention-data)
 (make-event
  '(def-svtv-refinement fq468-auth-metadata-retention fq468-auth-metadata-retention-data
    :svtv-spec fq468-auth-metadata-retention-spec :inclusive-overridekeys t
    :fsm g50-candidate-board-fsm))

 (make-event
  '(def-svtv-generalized-thm fq468-auth-metadata-latch-valid-algebra
    :svtv fq468-auth-metadata-retention :svtv-spec fq468-auth-metadata-retention-spec
    :input-vars () :input-var-bindings ((reset 1)) :spec-override-vars ()
    :override-vars (head pending source ready valid)
    :override-var-bindings ((lock 1) (fault 0) (rise-fault 0) (head-valid 1) (load-metadata 1))
    :unsigned-byte-hyps t :output-vars (next-valid)
    :hyp (and (<= 211920 head) (< head 214248) (< pending 32)
              (or (equal valid 0) (and (< 0 pending) (logbitp 2 source) (equal ready 1))))
    :concl (equal next-valid 1)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-admitted-metadata-load-starts-a-valid-response
    :svtv-spec-thmname fq468-auth-metadata-latch-valid-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-auth-metadata-latch-stall-algebra
    :svtv fq468-auth-metadata-retention :svtv-spec fq468-auth-metadata-retention-spec
    :input-vars () :input-var-bindings ((reset 1)) :spec-override-vars ()
    :override-vars (lock pending source ready data)
    :override-var-bindings ((fault 0) (rise-fault 0) (valid 1) (load-metadata 0))
    :unsigned-byte-hyps t :output-vars (next-valid next-data)
    :hyp (or (equal lock 0) (equal pending 0) (not (logbitp 2 source)) (equal ready 0))
    :concl (and (equal next-valid 1) (equal next-data data))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-buffered-metadata-stays-valid-and-stable-until-retirement
    :svtv-spec-thmname fq468-auth-metadata-latch-stall-algebra
    :eliminate-override-vars :all :rule-classes nil)))
