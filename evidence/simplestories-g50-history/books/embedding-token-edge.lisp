(in-package "SV")

(include-book "q-operand-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defsvtv$ fq468-embedding-token-edge :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low
   :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_machine.u_token_shell.u_fixed_embedding.start_valid_i"
     valid :cond valid-test :output valid-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.start_ready_o"
     ready :cond ready-test :output ready-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.fixed_token_i"
     token :cond token-test :output token-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.state_q"
     child-state :cond child-state-test :output child-state-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.aggregate_fault"
     fault :cond fault-test :output fault-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.clear_i"
     clear :cond clear-test :output clear-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.rst_n"
     reset :cond reset-test :output reset-seen))
   :outputs
   (("u_machine.u_machine.u_token_shell.tape_read_q" tape-latch)
    ("u_machine.u_machine.u_token_shell.embed_start_transfer" accept)))
  (:label rising
   :inputs (("core_clk_i" 1))
   :overrides
   (("u_machine.u_machine.u_token_shell.u_fixed_embedding.rst_n"
     rise-reset :cond rise-reset-test :output rise-reset-seen)))
  (:label after
   :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_machine.u_token_shell.u_fixed_embedding.rst_n"
     after-reset :cond after-reset-test :output after-reset-seen))
   :outputs
   (("u_machine.u_machine.u_token_shell.u_fixed_embedding.state_q" next-state)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.token_q" retained-token)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-embedding-token-data)
 (make-event '(def-svtv-refinement fq468-embedding-token-edge fq468-embedding-token-data
              :svtv-spec fq468-embedding-token-spec :inclusive-overridekeys t
              :fsm g50-candidate-board-fsm))

 (make-event
  '(def-svtv-generalized-thm fq468-embedding-start-transfer-algebra
    :svtv fq468-embedding-token-edge :svtv-spec fq468-embedding-token-spec
    :input-vars () :spec-override-vars () :override-vars (valid ready)
    :unsigned-byte-hyps t :output-vars (accept)
    :concl (equal accept (if (and (equal valid 1) (equal ready 1)) 1 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-embedding-start-is-the-physical-handshake
    :svtv-spec-thmname fq468-embedding-start-transfer-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-embedding-latch-algebra
    :svtv fq468-embedding-token-edge :svtv-spec fq468-embedding-token-spec
    :input-vars () :spec-override-vars () :override-vars (token)
    :override-var-bindings ((valid 1) (ready 1) (child-state 0) (fault 0)
                            (clear 0) (reset 1) (rise-reset 1) (after-reset 1))
    :unsigned-byte-hyps t :output-vars (next-state retained-token)
    :hyp (< token 4019)
    :concl (and (equal next-state 1) (equal retained-token token))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-embedding-latches-the-accepted-token
    :svtv-spec-thmname fq468-embedding-latch-algebra
    :eliminate-override-vars :all :rule-classes nil)))

(defthm fq468-g50-embedding-input-is-the-physical-tape-latch
  (equal (cadr (hons-get 'token-seen (fq468-embedding-token-edge-fsm-output-map)))
         (cadr (hons-get 'tape-latch (fq468-embedding-token-edge-fsm-output-map))))
  :hints (("Goal" :in-theory (enable fq468-embedding-token-edge-fsm-output-map)))
  :rule-classes nil)
