(in-package "SV")

(include-book "embedding-token-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/sv/svtv/override-part-selects" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

; token_tape_q is declared [0:2048], with twelve bits in each cell.
(defsvtv$ fq468-first-tape-edge :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low
   :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_machine.u_token_shell.append_transfer"
     append :cond append-test :output append-seen)
    ("u_machine.u_machine.u_token_shell.generated_commit"
     commit :cond commit-test :output commit-seen)
    ("u_machine.u_machine.u_token_shell.append_token_i"
     token :cond token-test :output token-seen)
    ("u_machine.u_machine.u_token_shell.tape_count_q"
     count :cond count-test :output count-seen)
    ("u_machine.u_machine.u_token_shell.state_q"
     phase :cond phase-test :output phase-seen)
    ("u_machine.u_machine.u_token_shell.replay_position_q"
     position :cond position-test :output position-seen)
    ("u_machine.u_machine.u_token_shell.token_tape_q"
     tape :cond tape-test :output tape-seen)))
  (:label rising :inputs (("core_clk_i" 1)))
  (:label after
   :inputs (("core_clk_i" 0))
   :outputs
   (("u_machine.u_machine.u_token_shell.token_tape_q" next-tape)
    ("u_machine.u_machine.u_token_shell.tape_read_q" read-token)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-first-tape-data)
 (make-event '(def-svtv-refinement fq468-first-tape-edge fq468-first-tape-data
              :svtv-spec fq468-first-tape-spec :inclusive-overridekeys t
              :fsm g50-candidate-board-fsm))

 (make-event
  '(def-svtv-generalized-thm fq468-first-tape-append-algebra
    :svtv fq468-first-tape-edge :svtv-spec fq468-first-tape-spec
    :input-vars () :spec-override-vars () :override-vars (token)
    :override-var-bindings ((append 1) (count 0))
    :unsigned-byte-hyps t :output-vars (next-tape)
    :output-parts ((4vec-part-select 24576 12 next-tape))
    :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
    :concl (equal (4vec-part-select 24576 12 next-tape) token)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-accepted-append-writes-empty-tape
    :svtv-spec-thmname fq468-first-tape-append-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-first-tape-hold-algebra
    :svtv fq468-first-tape-edge :svtv-spec fq468-first-tape-spec
    :input-vars () :spec-override-vars () :override-vars (append commit count)
    :override-var-bindings ((tape (4vec hi lo))) :lemma-svtv-run-args (:boolvars nil)
    :unsigned-byte-hyps t :output-vars (next-tape)
    :output-parts ((4vec-part-select 24576 12 next-tape))
    :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
    :hyp (and (unsigned-byte-p 24588 hi) (unsigned-byte-p 24588 lo)
              (integerp (4vec-part-select 24576 12 (4vec hi lo)))
              (or (not (equal count 0)) (and (equal append 0) (equal commit 0))))
    :concl (equal (4vec-part-select 24576 12 next-tape)
                  (4vec-part-select 24576 12 (4vec hi lo)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-tape-zero-retains-the-last-word
    :svtv-spec-thmname fq468-first-tape-hold-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-first-tape-read-algebra
    :svtv fq468-first-tape-edge :svtv-spec fq468-first-tape-spec
    :input-vars () :spec-override-vars () :override-vars ()
    :override-var-bindings ((phase 1) (position 0) (tape (4vec hi lo)))
    :lemma-svtv-run-args (:boolvars nil)
    :unsigned-byte-hyps t :output-vars (read-token)
    :hyp (and (unsigned-byte-p 24588 hi) (unsigned-byte-p 24588 lo)
              (integerp (4vec-part-select 24576 12 (4vec hi lo))))
    :concl (equal read-token (4vec-part-select 24576 12 (4vec hi lo)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-replay-zero-loads-the-written-tape-word
    :svtv-spec-thmname fq468-first-tape-read-algebra
    :eliminate-override-vars :all :rule-classes nil)))
