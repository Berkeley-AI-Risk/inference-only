(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-projection-result-adapter-ports ()
  (let* ((parent "u_machine.u_machine.u_six_layers.u_datapath.u_projection.")
         (child (concatenate 'string parent "u_shared_engine.")))
    `(defsvtv$ fq468-projection-result-adapter-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string child "engine_result_valid") engine-valid
           :cond valid-c :output engine-valid-seen)
          (,(concatenate 'string child "engine_result_row") engine-row
           :cond row-c :output engine-row-seen)
          (,(concatenate 'string child "engine_result_scaled") engine-raw
           :cond raw-c :output engine-raw-seen)
          (,(concatenate 'string child "engine_result_exponent") engine-exp
           :cond exp-c :output engine-exp-seen)
          (,(concatenate 'string child "engine_result_last") engine-last
           :cond last-c :output engine-last-seen))
         :outputs
         ((,(concatenate 'string parent "engine_result_valid") parent-valid)
          (,(concatenate 'string parent "engine_result_row") parent-row)
          (,(concatenate 'string parent "engine_result_scaled") parent-raw)
          (,(concatenate 'string parent "engine_result_exponent") parent-exp)
          (,(concatenate 'string parent "engine_result_group_last") parent-last)))
        (:label rise :inputs (("core_clk_i" 1)))
        (:label after :inputs (("core_clk_i" 0))
         :outputs (("core_clk_i" after-clock)))))))

(fq468-define-projection-result-adapter-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-projection-result-adapter-data)
 (make-event
  '(def-svtv-refinement fq468-projection-result-adapter-ports fq468-projection-result-adapter-data
     :svtv-spec fq468-projection-result-adapter-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-result-adapter-valid-algebra
     :svtv fq468-projection-result-adapter-ports :svtv-spec fq468-projection-result-adapter-spec
     :input-vars () :spec-override-vars () :override-vars (engine-valid)
     :unsigned-byte-hyps t :output-vars (parent-valid)
     :concl (equal parent-valid engine-valid)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-adapter-forwards-engine-result-valid
     :svtv-spec-thmname fq468-projection-result-adapter-valid-algebra
     :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-result-adapter-payload-algebra
     :svtv fq468-projection-result-adapter-ports :svtv-spec fq468-projection-result-adapter-spec
     :input-vars () :spec-override-vars () :override-vars (engine-row engine-raw engine-exp engine-last)
     :unsigned-byte-hyps t :output-vars (parent-row parent-raw parent-exp parent-last)
     :concl (and (equal parent-row engine-row)
                 (equal parent-raw engine-raw)
                 (equal parent-exp engine-exp)
                 (equal parent-last engine-last))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-adapter-forwards-engine-result-payload
     :svtv-spec-thmname fq468-projection-result-adapter-payload-algebra
     :eliminate-override-vars :all :rule-classes nil)))
