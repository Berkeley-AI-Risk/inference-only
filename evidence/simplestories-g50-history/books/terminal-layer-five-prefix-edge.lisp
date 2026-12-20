(in-package "SV")

(include-book "terminal-frame-relay" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defsvtv$ fq468-terminal-prefix-ports :design *g50-board-design*
  :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
  :stages
  ((:label low :inputs (("core_clk_i" 0))
    :overrides
    (("u_machine.u_machine.u_token_shell.private_layer_committed_prefixes_i"
      prefixes :cond prefixes-c :output prefixes-seen)
     ("u_machine.u_machine.u_token_shell.replay_position_q"
      position :cond position-c :output position-seen))
    :outputs
    (("u_machine.u_machine.u_token_shell.next_prefixes_match" next-matches)))))

(local (fgl::add-fgl-rewrite fq468-terminal-prefixes-match))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-terminal-prefix-data)
 (make-event
  '(def-svtv-refinement fq468-terminal-prefix-ports fq468-terminal-prefix-data
     :svtv-spec fq468-terminal-prefix-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-terminal-prefix-algebra
     :svtv fq468-terminal-prefix-ports :svtv-spec fq468-terminal-prefix-spec
     :input-vars () :spec-override-vars () :override-vars (prefixes position)
     :unsigned-byte-hyps t :hyp (< position 2048)
     :output-vars (next-matches)
     :concl (equal next-matches (if (fq468-terminal-prefixes-match 6 prefixes (+ 1 position)) 1 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-shell-commit-check-compares-all-six-physical-prefixes
     :svtv-spec-thmname fq468-terminal-prefix-algebra
     :eliminate-override-vars :all :rule-classes nil)))
