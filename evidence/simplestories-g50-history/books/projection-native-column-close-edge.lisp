(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-projection-column-close-ports ()
  (let* ((parent "u_machine.u_machine.u_six_layers.u_datapath.u_projection.")
         (adapter (concatenate 'string parent "u_shared_engine."))
         (engine (concatenate 'string adapter "u_engine.")))
    `(defsvtv$ fq468-projection-column-close-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string adapter "state_q") adapter-phase :cond adapter-c :output adapter-seen)
          (,(concatenate 'string engine "state_q") phase :cond phase-c :output phase-seen))
         :outputs
         ((,(concatenate 'string parent "weight_transfer") parent-take)
          (,(concatenate 'string engine "weight_fire") engine-take)))))))

(fq468-define-projection-column-close-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-projection-column-close-data)
 (make-event
  '(def-svtv-refinement fq468-projection-column-close-ports fq468-projection-column-close-data
     :svtv-spec fq468-projection-column-close-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-column-close-transfer-algebra
     :svtv fq468-projection-column-close-ports :svtv-spec fq468-projection-column-close-spec
     :input-vars () :spec-override-vars () :override-vars (phase)
     :override-var-bindings ((adapter-phase 3))
     :unsigned-byte-hyps t :output-vars (parent-take engine-take)
     :hyp (or (equal phase 3) (equal phase 4))
     :concl (and (equal parent-take 0) (equal engine-take 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-wait-and-drain-or-emit-block-column-transfers
     :svtv-spec-thmname fq468-projection-column-close-transfer-algebra
     :eliminate-override-vars :all :rule-classes nil)))
