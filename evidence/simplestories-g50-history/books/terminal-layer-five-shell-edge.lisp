(in-package "SV")

(include-book "kv-guard-hash-control-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-terminal-layer-five-shell-ports ()
  (let* ((path "u_machine.u_machine.u_token_shell.")
         (reset (concatenate 'string path "rst_n"))
         (wires '(("clear_i" clear clear-c clear-seen nil)
                  ("model_lock_i" locked locked-c locked-seen nil)
                  ("upstream_fault_i" upstream upstream-c upstream-seen nil)
                  ("child_fault" child child-c child-seen nil)
                  ("lock_fault" lock-fault lock-fault-c lock-fault-seen nil)
                  ("watchdog_fault" watchdog watchdog-c watchdog-seen nil)
                  ("public_protocol_fault" public-fault public-fault-c public-fault-seen nil)
                  ("private_protocol_fault" private-fault private-fault-c private-fault-seen nil)
                  ("private_layer_result_valid_i" valid valid-c valid-seen nil)
                  ("private_layer_result_index_i" row row-c row-seen nil)
                  ("private_layer_result_mantissa_i" word word-c word-seen nil)
                  ("private_layer_result_exponent_i" exponent exponent-c exponent-seen nil)
                  ("private_layer_result_last_i" last-row last-c last-seen nil)
                  ("private_layer_done_valid_i" done done-c done-seen nil)
                  ("private_layer_busy_i" busy busy-c busy-seen nil)
                  ("next_prefixes_match" prefixes prefixes-c prefixes-seen nil)))
         (registers '(("state_q" phase phase-c phase-seen next-phase)
                      ("fail_q" fail fail-c fail-seen next-fail)
                      ("capture_index_q" cursor cursor-c cursor-seen next-cursor)
                      ("layer5_exponent_q" code code-c code-seen next-code)
                      ("last_hidden_valid_q" hidden hidden-c hidden-seen next-hidden)
                      ("tape_count_q" tape tape-c tape-seen next-tape)
                      ("replay_position_q" position position-c position-seen next-position)
                      ("committed_count_q" committed committed-c committed-seen next-committed))))
    `(defsvtv$ fq468-terminal-layer-five-shell-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides ((,reset reset-low :cond reset-low-c :output reset-low-seen)
                     ,@(fq468-kv-hash-register-ports path wires nil)
                     ,@(fq468-kv-hash-register-ports path registers nil))
         :outputs ((,(concatenate 'string path "private_layer_result_ready_o") ready)
                   (,(concatenate 'string path "layer_result_transfer") stored)
                   (,(concatenate 'string path "private_layer_done_ready_o") done-ready)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,reset reset-rise :cond reset-rise-c :output reset-rise-seen)
                     (,(concatenate 'string path "clear_i") clear-rise :cond clear-rise-c :output clear-rise-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,reset reset-after :cond reset-after-c :output reset-after-seen))
         :outputs ,(fq468-kv-hash-register-ports path registers t))))))

(fq468-define-terminal-layer-five-shell-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-terminal-layer-five-shell-data)
 (make-event
  '(def-svtv-refinement fq468-terminal-layer-five-shell-ports fq468-terminal-layer-five-shell-data
     :svtv-spec fq468-terminal-layer-five-shell-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-terminal-layer-five-capture-algebra
     :svtv fq468-terminal-layer-five-shell-ports :svtv-spec fq468-terminal-layer-five-shell-spec
     :input-vars () :spec-override-vars () :override-vars (valid row word exponent last-row cursor code position)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1) (clear 0) (clear-rise 0)
                             (locked 1) (upstream 0) (child 0) (lock-fault 0) (watchdog 0)
                             (public-fault 0) (private-fault 0) (fail 0) (phase 8))
     :unsigned-byte-hyps t
     :output-vars (ready stored next-cursor next-code next-position next-phase next-fail)
     :concl (let* ((last (equal cursor 255))
                   (bad (and (equal valid 1)
                             (or (not (equal row cursor)) (not (equal last-row (if last 1 0)))
                                 (equal word 32768) (and (not (equal cursor 0)) (not (equal exponent code))))))
                   (take (and (equal valid 1) (not bad))))
              (and (equal ready 1) (equal stored valid)
                   (equal next-cursor (if take (if last 0 (+ 1 cursor)) cursor))
                   (equal next-code (if (and take (equal cursor 0)) exponent code))
                   (equal next-position position)
                   (equal next-phase (cond (bad 31) ((and take last) 9) (t 8)))
                   (equal next-fail (if bad 1 0))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-shell-captures-the-layer-five-row-and-its-first-exponent
     :svtv-spec-thmname fq468-terminal-layer-five-capture-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-terminal-layer-five-commit-algebra
     :svtv fq468-terminal-layer-five-shell-ports :svtv-spec fq468-terminal-layer-five-shell-spec
     :input-vars () :spec-override-vars () :override-vars (phase done busy prefixes tape position committed hidden)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1) (clear 0) (clear-rise 0)
                             (locked 1) (upstream 0) (child 0) (lock-fault 0) (watchdog 0)
                             (public-fault 0) (private-fault 0) (fail 0))
     :unsigned-byte-hyps t :hyp (and (member-equal phase '(9 10)) (< position 2048))
     :output-vars (ready done-ready next-committed next-position next-hidden next-phase next-fail)
     :concl (let* ((waiting-done (equal phase 9))
                   (commit (and (not waiting-done) (equal busy 0) (equal prefixes 1)))
                   (bad (and (not waiting-done) (equal busy 0) (equal prefixes 0)))
                   (count (+ 1 position))
                   (replay-more (and commit (< count tape))))
              (and (equal ready 0) (equal done-ready (if waiting-done 1 0))
                   (equal next-committed (if commit count committed))
                   (equal next-position (if replay-more count position))
                   (equal next-hidden (if commit 1 hidden))
                   (equal next-phase (cond (waiting-done (if (equal done 1) 10 9))
                                           (bad 31) (replay-more 1) (commit 11) (t 10)))
                   (equal next-fail (if bad 1 0))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-shell-finishes-a-committed-layer-five-frame-or-replays-the-next-position
     :svtv-spec-thmname fq468-terminal-layer-five-commit-algebra
     :eliminate-override-vars :all :rule-classes nil)))
