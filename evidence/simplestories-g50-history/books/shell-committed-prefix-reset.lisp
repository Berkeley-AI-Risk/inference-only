(in-package "SV")

(include-book "shell-committed-prefix-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (defattach fgl::fgl-satlink-config hc-checked-solver))
(value-triple (acl2::tshell-ensure))

(defsvtv$ fq468-shell-committed-prefix-reset-ports :design *g50-board-design*
  :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
  :stages
  ((:label low :inputs (("core_clk_i" 0) ("reset_n_i" rst-low)))
   (:label rise :inputs (("core_clk_i" 1) ("reset_n_i" rst-rise)))
   (:label after :inputs (("core_clk_i" 0) ("reset_n_i" rst-after))
    :outputs (("u_machine.u_machine.u_token_shell.state_q" phase)
              ("u_machine.u_machine.u_token_shell.tape_count_q" tape)
              ("u_machine.u_machine.u_token_shell.committed_count_q" committed)
              ("u_machine.u_machine.u_token_shell.replay_position_q" position)
              ("u_machine.u_machine.u_token_shell.fail_q" fail)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-shell-committed-prefix-reset-data)
 (make-event
  '(def-svtv-refinement fq468-shell-committed-prefix-reset-ports fq468-shell-committed-prefix-reset-data
     :svtv-spec fq468-shell-committed-prefix-reset-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-shell-committed-prefix-reset-algebra
     :svtv fq468-shell-committed-prefix-reset-ports :svtv-spec fq468-shell-committed-prefix-reset-spec
     :input-vars () :spec-override-vars () :override-vars ()
     :input-var-bindings ((rst-low 0) (rst-rise 0) (rst-after 0))
     :unsigned-byte-hyps t :output-vars (phase tape committed position fail)
     :concl (equal (list phase tape committed position fail) '(0 0 0 0 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-sampled-board-reset-clears-the-physical-shell-prefix
     :svtv-spec-thmname fq468-shell-committed-prefix-reset-algebra
     :eliminate-override-vars :all :rule-classes nil)))

(defund fq468-shell-committed-prefix-reset-clock (k envs outs)
  (and (fq468-clock (fq468-shell-committed-prefix-reset-ports-fsm-constraints) k envs outs)
       (equal (lhs-eval-zx '("reset_n_i") (nth k envs)) 0)
       (equal (lhs-eval-zx '("reset_n_i") (nth (+ 1 k) envs)) 0)
       (equal (lhs-eval-zx '("reset_n_i") (nth (+ 2 k) envs)) 0)))

(defthm fq468-g50-sampled-board-reset-starts-an-empty-committed-prefix
  (let ((outs (fq468-outputs envs initst))
        (after (+ 2 k)))
    (implies (fq468-shell-committed-prefix-reset-clock k envs outs)
             (and (equal (fq468-shell-commit-count-pin 'phase-seen after outs) 0)
                  (equal (fq468-shell-commit-count-pin 'position-seen after outs) 0)
                  (equal (fq468-shell-commit-count-pin 'fail-seen after outs) 0)
                  (equal (fq468-shell-prefix-pin 'tape-seen after outs) 0)
                  (equal (fq468-shell-prefix-pin 'committed-seen after outs) 0))))
  :hints (("Goal"
           :use ((:instance fq468-g50-sampled-board-reset-clears-the-physical-shell-prefix
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-shell-committed-prefix-reset-clock fq468-clock fq468-outputs
                            fq468-shell-commit-count-pin fq468-shell-prefix-pin
                            (:e fq468-shell-committed-prefix-reset-ports-fsm-output-map)
                            (:e fq468-terminal-layer-five-shell-ports-fsm-output-map)
                            (:e fq468-shell-prefix-admission-ports-fsm-output-map))
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)
