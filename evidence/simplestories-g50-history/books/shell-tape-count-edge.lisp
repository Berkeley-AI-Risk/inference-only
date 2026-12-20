(in-package "SV")

(include-book "kv-guard-hash-control-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))

(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-tape-count-ports ()
  (let* ((path "u_machine.u_machine.u_token_shell.")
         (reset (concatenate 'string path "rst_n"))
         (clear (concatenate 'string path "clear_i"))
         (registers '(("tape_count_q" count count-c count-seen next-count)))
         (controls '(("state_q" phase phase-c phase-seen nil)
                     ("ddr_owner_q" owner owner-c owner-seen nil)
                     ("fail_q" fail fail-c fail-seen nil)
                     ("model_lock_i" locked locked-c locked-seen nil)
                     ("upstream_fault_i" upstream upstream-c upstream-seen nil)
                     ("child_fault" child child-c child-seen nil)
                     ("lock_fault" lock-fault lock-fault-c lock-fault-seen nil)
                     ("watchdog_fault" watchdog watchdog-c watchdog-seen nil)
                     ("public_protocol_fault" public-fault public-fault-c public-fault-seen nil)
                     ("private_protocol_fault" private-fault private-fault-c private-fault-seen nil)
                     ("committed_prefixes_match" matching matching-c matching-seen nil)
                     ("append_valid_i" append-valid append-valid-c append-valid-seen nil)
                     ("append_token_i" append-token append-token-c append-token-seen nil)
                     ("step_valid_i" step-valid step-valid-c step-valid-seen nil)
                     ("private_head_result_valid_i" extra-row extra-row-c extra-row-seen nil)
                     ("head_terminals_complete" complete complete-c complete-seen nil)
                     ("completing_winner" winner winner-c winner-seen nil))))
    `(defsvtv$ fq468-shell-tape-count-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides ((,reset reset-low :cond reset-low-c :output reset-low-seen)
                     (,clear clear-low :cond clear-low-c :output clear-low-seen)
                     ,@(fq468-kv-hash-register-ports path controls nil)
                     ,@(fq468-kv-hash-register-ports path registers nil))
         :outputs ((,(concatenate 'string path "append_transfer") append)
                   (,(concatenate 'string path "generated_commit") generated)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,reset reset-rise :cond reset-rise-c :output reset-rise-seen)
                     (,clear clear-rise :cond clear-rise-c :output clear-rise-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,reset reset-after :cond reset-after-c :output reset-after-seen))
         :outputs ,(fq468-kv-hash-register-ports path registers t))))))

(fq468-define-tape-count-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-shell-tape-count-data)
 (make-event
  '(def-svtv-refinement fq468-shell-tape-count-ports fq468-shell-tape-count-data
     :svtv-spec fq468-shell-tape-count-spec :inclusive-overridekeys t
     :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-shell-tape-count-changes-qualify-an-indexed-write
     :svtv fq468-shell-tape-count-ports :svtv-spec fq468-shell-tape-count-spec
     :input-vars () :spec-override-vars ()
     :override-vars (phase owner fail locked upstream child lock-fault watchdog public-fault private-fault
                    matching append-valid step-valid extra-row complete winner count)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                             (clear-low 0) (clear-rise 0))
     :lemma-args (:rule-classes nil) :rule-classes nil
     :unsigned-byte-hyps t :output-vars (append generated next-count)
     :concl
     (and (unsigned-byte-p 1 append)
          (unsigned-byte-p 1 generated)
          (or (equal next-count count)
              (and (< count 2049)
                   (equal next-count (+ 1 count))
                   (or (equal append 1) (equal generated 1))))
          (implies (equal append 1)
                   (and (equal append-valid 1) (< count 2048) (equal generated 0)))
          (implies (equal generated 1)
                   (and (< count 2049) (< winner 4019))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-live-tape-count-grows-only-with-a-physical-write
     :svtv-spec-thmname fq468-shell-tape-count-changes-qualify-an-indexed-write
     :eliminate-override-vars :all :rule-classes nil)))
