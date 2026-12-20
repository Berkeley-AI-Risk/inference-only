(in-package "SV")

(include-book "step-tape-phase-cases" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

; The idle, token-hold and CLEAR-drain states must have an empty tape
; or an uncommitted suffix. Equality is legal between layer retirement
; and publication. During computation, the cursor still names a slot.
(defund fq676-shell-invariant (phase fail owner tape committed position)
  (and (unsigned-byte-p 5 phase) (unsigned-byte-p 1 fail) (unsigned-byte-p 1 owner)
       (unsigned-byte-p 12 tape) (unsigned-byte-p 12 committed) (unsigned-byte-p 12 position)
       (<= committed tape) (<= tape 2049)
       (implies (or (equal phase 0) (equal phase 22) (equal phase 23))
                (or (equal tape 0) (< committed tape)))
       (implies (and (<= 1 phase) (<= phase 20)) (< position tape))
       (or (equal owner 0) (equal phase 3) (equal phase 4)
           (equal phase 23) (equal phase 31))))

; Both transfers and replay_is_needed are computed by the native RTL.
; In particular neither an empty-tape STEP nor an oversized APPEND
; can be manufactured by independently overriding a transfer wire.
(defconst *fq676-registers*
  '(("state_q" phase phase-c phase-seen next-phase 5)
    ("fail_q" fail fail-c fail-seen next-fail 1)
    ("ddr_owner_q" owner owner-c owner-seen next-owner 1)
    ("tape_count_q" tape tape-c tape-seen next-tape 12)
    ("committed_count_q" committed committed-c committed-seen next-committed 12)
    ("replay_position_q" position position-c position-seen next-position 12)))

(defun fq676-remove-registers (contacts)
  (if (endp contacts)
      nil
    (if (assoc-equal (caar contacts) *fq676-registers*)
        (fq676-remove-registers (cdr contacts))
      (cons (car contacts) (fq676-remove-registers (cdr contacts))))))

(defconst *fq676-contacts*
  (append *fq676-registers*
          (fq676-remove-registers *fq661-step-phase-contacts*)
          '(("model_lock_i" locked locked-c locked-seen nil 1)
            ("committed_prefixes_match" matching matching-c matching-seen nil 1)
            ("append_valid_i" append-valid append-valid-c append-valid-seen nil 1)
            ("step_valid_i" step-valid step-valid-c step-valid-seen nil 1)
            ("private_head_result_valid_i" extra-row extra-row-c extra-row-seen nil 1)
            ("head_terminals_complete" complete complete-c complete-seen nil 1)
            ("completing_winner" winner winner-c winner-seen nil 12 publish)
            ("token_transfer" token-take token-take-c token-take-seen nil 1)
            ("embed_busy" embed-busy embed-busy-c embed-busy-seen nil 1)
            ("rms_busy" rms-busy rms-busy-c rms-busy-seen nil 1)
            ("argmax_busy" argmax-busy argmax-busy-c argmax-busy-seen nil 1)
            ("cleared_prefixes_match" cleared cleared-c cleared-seen nil 1))))

(defmacro fq676-define-ports ()
  (let* ((path "u_machine.u_machine.u_token_shell.")
         (reset (concatenate 'string path "rst_n"))
         (clear (concatenate 'string path "clear_i")))
    `(defsvtv$ fq676-step-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0) ("reset_n_i" board-low))
         :overrides ((,reset reset-low :cond reset-low-c :output reset-low-seen)
                     (,clear clear-low :cond clear-low-c :output clear-low-seen)
                     ,@(fq468-kv-hash-register-ports path (fq661-step-phase-port-fields *fq676-contacts*) nil))
         :outputs ((,(concatenate 'string path "step_transfer") step-take)
                   (,(concatenate 'string path "replay_is_needed") need-replay)))
        (:label rise :inputs (("core_clk_i" 1) ("reset_n_i" board-rise))
         :overrides ((,reset reset-rise :cond reset-rise-c :output reset-rise-seen)
                     (,clear clear-rise :cond clear-rise-c :output clear-rise-seen)))
        (:label after :inputs (("core_clk_i" 0) ("reset_n_i" board-after))
         :overrides ((,reset reset-after :cond reset-after-c :output reset-after-seen))
         :outputs ,(fq468-kv-hash-register-ports path (fq661-step-phase-port-fields *fq676-registers*) t))))))

(fq676-define-ports)
(def-svtv-data-export fq676-step-data)

(encapsulate nil
 (local (defattach fgl::fgl-satlink-config hc-checked-solver))
 (local (value-triple (acl2::tshell-ensure)))
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-refinement fq676-step-ports fq676-step-data
     :svtv-spec fq676-step-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq676-reset-algebra
     :svtv fq676-step-ports :svtv-spec fq676-step-spec
     :input-vars () :spec-override-vars () :override-vars ()
     :input-var-bindings ((board-low 0) (board-rise 0) (board-after 0))
     :output-vars (next-phase next-fail next-owner next-tape next-committed next-position)
     :concl (equal (list next-phase next-fail next-owner next-tape next-committed next-position)
                   '(0 0 0 0 0 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq676-g50-reset-initializes-the-shell-registers
     :svtv-spec-thmname fq676-reset-algebra :eliminate-override-vars :all :rule-classes nil)))
