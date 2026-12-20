(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (defattach fgl::fgl-satlink-config hc-checked-solver))
(value-triple (acl2::tshell-ensure))

(defsvtv$ fq468-guarded-clear-fanout-ports :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low :inputs (("core_clk_i" 0))
   :overrides (("u_machine.u_kv_integrity.clear_i" clear :cond clear-c :output clear-seen)
               ("u_machine.u_machine.machine_active" active :cond active-c :output active-seen))
   :outputs (("u_machine.u_machine.u_token_shell.clear_i" shell-clear)
             ("u_machine.u_boundary.core_clear_active" boundary-clear)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-guarded-clear-fanout-data)
 (make-event
  '(def-svtv-refinement fq468-guarded-clear-fanout-ports fq468-guarded-clear-fanout-data
     :svtv-spec fq468-guarded-clear-fanout-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-guarded-clear-fanout-algebra
     :svtv fq468-guarded-clear-fanout-ports :svtv-spec fq468-guarded-clear-fanout-spec
     :input-vars () :spec-override-vars () :override-vars (clear active)
     :unsigned-byte-hyps t :output-vars (shell-clear boundary-clear)
     :concl (and (equal shell-clear (if (equal active 1) clear 0))
                 (equal boundary-clear clear))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-physical-clear-reaches-the-guard-and-ddr-boundary
     :svtv-spec-thmname fq468-guarded-clear-fanout-algebra
     :eliminate-override-vars :all :rule-classes nil)))
