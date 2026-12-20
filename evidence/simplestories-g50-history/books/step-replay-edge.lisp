(in-package "SV")

(include-book "first-tape-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defsvtv$ fq468-step-replay-edge :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low
   :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_machine.u_token_shell.append_valid_i" append-valid :cond av-test :output append-valid-seen)
    ("u_machine.u_machine.u_token_shell.append_ready_o" append-ready :cond ar-test :output append-ready-seen)
    ("u_machine.u_machine.u_token_shell.step_valid_i" step-valid :cond sv-test :output step-valid-seen)
    ("u_machine.u_machine.u_token_shell.step_ready_o" step-ready :cond sr-test :output step-ready-seen)
    ("u_machine.u_machine.u_token_shell.append_transfer" append :cond append-test :output append-event)
    ("u_machine.u_machine.u_token_shell.step_transfer" step :cond step-test :output step-event)
    ("u_machine.u_machine.u_token_shell.embed_start_valid" embed-valid :cond ev-test :output embed-offer)
    ("u_machine.u_machine.u_token_shell.embed_start_ready" embed-ready :cond er-test :output embed-ready-seen)
    ("u_machine.u_machine.u_token_shell.state_q" phase :cond phase-test :output phase-seen)
    ("u_machine.u_machine.u_token_shell.tape_count_q" count :cond count-test :output count-seen)
    ("u_machine.u_machine.u_token_shell.committed_count_q" committed :cond committed-test :output committed-seen)
    ("u_machine.u_machine.u_token_shell.ddr_owner_q" owner :cond owner-test :output owner-seen)
    ("u_machine.u_machine.u_token_shell.tape_read_q" latch :cond latch-test :output latch-seen)
    ("u_machine.u_machine.u_token_shell.rst_n" reset :cond reset-test :output reset-seen)
    ("u_machine.u_machine.u_token_shell.clear_i" clear :cond clear-test :output clear-seen)
    ("u_machine.u_machine.u_token_shell.fail_q" fail :cond fail-test :output fail-seen)
    ("u_machine.u_machine.u_token_shell.model_lock_i" lock :cond lock-test :output lock-seen)
    ("u_machine.u_machine.u_token_shell.upstream_fault_i" upstream :cond upstream-test :output upstream-seen)
    ("u_machine.u_machine.u_token_shell.child_fault" child-fault :cond cf-test :output child-fault-seen)
    ("u_machine.u_machine.u_token_shell.lock_fault" lock-fault :cond lf-test :output lock-fault-seen)
    ("u_machine.u_machine.u_token_shell.watchdog_fault" watchdog :cond wd-test :output watchdog-seen)
    ("u_machine.u_machine.u_token_shell.public_protocol_fault" public-fault :cond pf-test :output public-fault-seen)
    ("u_machine.u_machine.u_token_shell.private_protocol_fault" private-fault :cond pvf-test :output private-fault-seen)
    ("u_machine.u_machine.u_token_shell.committed_prefixes_match" prefixes :cond prefixes-test :output prefixes-seen))
   )
  (:label rising
   :inputs (("core_clk_i" 1))
   :overrides
   (("u_machine.u_machine.u_token_shell.rst_n" rise-reset :cond rr-test :output rise-reset-seen)))
  (:label after
   :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_machine.u_token_shell.rst_n" after-reset :cond ar2-test :output after-reset-seen))
   :outputs
   (("u_machine.u_machine.u_token_shell.state_q" next-phase)
    ("u_machine.u_machine.u_token_shell.tape_count_q" next-count)
    ("u_machine.u_machine.u_token_shell.committed_count_q" next-committed)
    ("u_machine.u_machine.u_token_shell.ddr_owner_q" next-owner)
    ("u_machine.u_machine.u_token_shell.replay_position_q" next-position)
    ("u_machine.u_machine.u_token_shell.tape_read_q" next-latch)
    ("u_machine.u_machine.u_token_shell.fail_q" next-fail)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-step-replay-data)
 (make-event '(def-svtv-refinement fq468-step-replay-edge fq468-step-replay-data
              :svtv-spec fq468-step-replay-spec :inclusive-overridekeys t
              :fsm g50-candidate-board-fsm))

 (make-event
  '(def-svtv-generalized-thm fq468-command-transfer-algebra
    :svtv fq468-step-replay-edge :svtv-spec fq468-step-replay-spec
    :input-vars () :spec-override-vars ()
    :override-vars (append-valid append-ready step-valid step-ready)
    :unsigned-byte-hyps t :output-vars (append-event step-event)
    :concl (and (equal append-event (if (and (equal append-valid 1) (equal append-ready 1)) 1 0))
                (equal step-event (if (and (equal step-valid 1) (equal step-ready 1)) 1 0)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-shell-commands-are-physical-handshakes
    :svtv-spec-thmname fq468-command-transfer-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-no-replay-latch-algebra
    :svtv fq468-step-replay-edge :svtv-spec fq468-step-replay-spec
    :input-vars () :spec-override-vars ()
    :override-vars (phase latch)
    :unsigned-byte-hyps t :output-vars (next-latch)
    :hyp (not (equal phase 1))
    :concl (equal next-latch latch)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-disabled-tape-read-retains-the-latch
    :svtv-spec-thmname fq468-no-replay-latch-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-empty-append-count-algebra
    :svtv fq468-step-replay-edge :svtv-spec fq468-step-replay-spec
    :input-vars () :spec-override-vars () :override-vars (append count)
    :override-var-bindings ((phase 0) (step 0) (committed 0) (owner 0)
                            (reset 1) (rise-reset 1) (after-reset 1) (clear 0) (fail 0)
                            (lock 1) (upstream 0) (child-fault 0) (lock-fault 0)
                            (watchdog 0) (public-fault 0) (private-fault 0) (prefixes 1))
    :unsigned-byte-hyps t :output-vars (next-phase next-count next-committed next-owner next-fail)
    :hyp (< count 2048)
    :concl (and (equal next-phase 0) (equal next-count (+ count append))
                (equal next-committed 0) (equal next-owner 0) (equal next-fail 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-idle-append-advances-only-the-tape-count
    :svtv-spec-thmname fq468-empty-append-count-algebra
    :eliminate-override-vars :all :rule-classes nil))

 ;; An idle shell with a single uncommitted token must replay cell zero.
 (make-event
  '(def-svtv-generalized-thm fq468-first-step-replays-zero-algebra
    :svtv fq468-step-replay-edge :svtv-spec fq468-step-replay-spec
    :input-vars () :spec-override-vars () :override-vars ()
    :override-var-bindings ((phase 0) (append 0) (step 1) (count 1) (committed 0) (owner 0)
                            (reset 1) (rise-reset 1) (after-reset 1) (clear 0) (fail 0)
                            (lock 1) (upstream 0) (child-fault 0) (lock-fault 0)
                            (watchdog 0) (public-fault 0) (private-fault 0) (prefixes 1))
    :unsigned-byte-hyps t :output-vars (next-phase next-position next-count next-committed next-owner next-fail)
    :concl (and (equal next-phase 1) (equal next-position 0)
                (equal next-count 1) (equal next-committed 0)
                (equal next-owner 0) (equal next-fail 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-first-accepted-step-starts-replay-at-zero
    :svtv-spec-thmname fq468-first-step-replays-zero-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-first-replay-postread-algebra
    :svtv fq468-step-replay-edge :svtv-spec fq468-step-replay-spec
    :input-vars () :spec-override-vars () :override-vars ()
    :override-var-bindings ((phase 1) (reset 1) (rise-reset 1) (after-reset 1) (clear 0) (fail 0)
                            (upstream 0) (child-fault 0) (lock-fault 0)
                            (watchdog 0) (public-fault 0) (private-fault 0) (lock 1))
    :unsigned-byte-hyps t :output-vars (next-phase next-fail)
    :concl (and (equal next-phase 2) (equal next-fail 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-first-replay-enters-embedding-start
    :svtv-spec-thmname fq468-first-replay-postread-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-first-embedding-offer-algebra
    :svtv fq468-step-replay-edge :svtv-spec fq468-step-replay-spec
    :input-vars () :spec-override-vars () :override-vars ()
    :override-var-bindings ((phase 2) (clear 0) (fail 0) (upstream 0) (child-fault 0))
    :unsigned-byte-hyps t :output-vars (embed-offer)
    :concl (equal embed-offer 1)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-first-embedding-offers-start
    :svtv-spec-thmname fq468-first-embedding-offer-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-first-embedding-stall-algebra
    :svtv fq468-step-replay-edge :svtv-spec fq468-step-replay-spec
    :input-vars () :spec-override-vars () :override-vars ()
    :override-var-bindings ((phase 2) (embed-ready 0) (reset 1) (rise-reset 1) (after-reset 1)
                            (clear 0) (fail 0)
                            (upstream 0) (child-fault 0) (lock-fault 0)
                            (watchdog 0) (public-fault 0) (private-fault 0) (lock 1))
    :unsigned-byte-hyps t :output-vars (next-phase next-fail)
    :concl (and (equal next-phase 2) (equal next-fail 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-first-embedding-waits-for-ready
    :svtv-spec-thmname fq468-first-embedding-stall-algebra
    :eliminate-override-vars :all :rule-classes nil)))
