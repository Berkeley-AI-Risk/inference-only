(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-head-shell-clock ()
  (let* ((p "u_machine.u_machine.u_token_shell.")
         (rst (concatenate 'string p "rst_n")))
    `(defsvtv$ fq468-head-shell-clock :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,rst rst-low :cond rl-c :output rl-seen)
          (,(concatenate 'string p "state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string p "tape_count_q") count :cond count-c :output count-seen)
          (,(concatenate 'string p "generated_token_q") generated :cond gt-c :output gt-seen)
          (,(concatenate 'string p "head_done_seen_q") done-seen :cond ds-c :output ds-seen)
          (,(concatenate 'string p "winner_seen_q") winner-seen :cond ws-c :output ws-seen)
          (,(concatenate 'string p "winner_token_q") held :cond held-c :output held-seen)
          (,(concatenate 'string p "argmax_winner_token") offered :cond of-c :output of-seen)
          (,(concatenate 'string p "argmax_winner_valid") winner-valid :cond wv-c :output wv-seen)
          (,(concatenate 'string p "private_head_done_valid_i") done-valid :cond dv-c :output dv-seen)
          (,(concatenate 'string p "private_head_result_valid_i") extra-row :cond extra-c :output extra-seen)
          (,(concatenate 'string p "head_last_transfer") last-row :cond last-c :output last-seen)
          (,(concatenate 'string p "append_valid_i") append-valid :cond av-c :output av-seen)
          (,(concatenate 'string p "token_ready_i") ready :cond ready-c :output ready-seen)
          (,(concatenate 'string p "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string p "model_lock_i") locked :cond lk-c :output lk-seen)
          (,(concatenate 'string p "fail_q") fail :cond fail-c :output fail-seen)
          (,(concatenate 'string p "upstream_fault_i") upstream :cond up-c :output up-seen)
          (,(concatenate 'string p "child_fault") child-fault :cond cf-c :output cf-seen)
          (,(concatenate 'string p "lock_fault") lock-fault :cond lf-c :output lf-seen)
          (,(concatenate 'string p "watchdog_fault") watchdog :cond wd-c :output wd-seen)
          (,(concatenate 'string p "public_protocol_fault") public-fault :cond puf-c :output puf-seen)
          (,(concatenate 'string p "private_protocol_fault") private-fault :cond prf-c :output prf-seen))
         :outputs
         ((,(concatenate 'string p "private_head_done_ready_o") done-ready)
          (,(concatenate 'string p "argmax_winner_ready") winner-ready)
          (,(concatenate 'string p "head_done_transfer") done-transfer)
          (,(concatenate 'string p "winner_transfer") winner-transfer)
          (,(concatenate 'string p "head_terminals_complete") completed)
          (,(concatenate 'string p "completing_winner") selected)
          (,(concatenate 'string p "generated_commit") commit)
          (,(concatenate 'string p "append_transfer") append)
          (,(concatenate 'string p "token_valid_o") valid)
          (,(concatenate 'string p "token_o") token)
          (,(concatenate 'string p "token_transfer") release)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,rst rst-rise :cond rr-c :output rr-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,rst rst-after :cond ra-c :output ra-seen))
         :outputs
         ((,(concatenate 'string p "state_q") next-phase)
          (,(concatenate 'string p "tape_count_q") next-count)
          (,(concatenate 'string p "fail_q") next-fail)
          (,(concatenate 'string p "generated_token_q") next-generated)
          (,(concatenate 'string p "head_done_seen_q") next-done-seen)
          (,(concatenate 'string p "winner_seen_q") next-winner-seen)
          (,(concatenate 'string p "winner_token_q") next-held)))))))

(fq468-define-head-shell-clock)

(defmacro fq468-head-shell-theorem (name local-name
                                    &key variables bindings outputs (hyp 't) concl)
  `(progn
     (make-event
      '(def-svtv-generalized-thm ,local-name
         :svtv fq468-head-shell-clock :svtv-spec fq468-head-shell-clock-spec
         :input-vars () :spec-override-vars () :override-vars ,variables
         :override-var-bindings ,bindings
         :unsigned-byte-hyps t :output-vars ,outputs
         :hyp ,hyp :concl ,concl))
     (make-event
      '(def-svtv-to-fsm-thm ,name :svtv-spec-thmname ,local-name
         :eliminate-override-vars :all :rule-classes nil))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-head-shell-clock-data)
 (make-event
  '(def-svtv-refinement fq468-head-shell-clock fq468-head-shell-clock-data
     :svtv-spec fq468-head-shell-clock-spec :inclusive-overridekeys t
     :fsm g50-candidate-board-fsm))

 (fq468-head-shell-theorem
  fq468-g50-head-final-row-opens-the-terminal-acknowledgements fq468-head-final-row-algebra
  :variables (done-seen done-valid winner-seen count generated held)
  :bindings ((phase 20) (last-row 1) (rst-low 1) (rst-rise 1) (rst-after 1)
             (clear 0) (locked 1) (fail 0) (upstream 0) (child-fault 0) (lock-fault 0)
             (watchdog 0) (public-fault 0) (private-fault 0))
  :outputs (next-phase next-count next-fail next-generated next-done-seen next-winner-seen next-held)
  :concl (and (equal next-phase 21) (equal next-count count) (equal next-fail 0)
              (equal next-generated generated) (equal next-held held)
              (equal next-winner-seen winner-seen)
              (equal next-done-seen (if (or (equal done-seen 1) (equal done-valid 1)) 1 0))))

 (fq468-head-shell-theorem
  fq468-g50-head-terminal-acknowledgements-authorize-the-selected-token fq468-head-acks-algebra
  :variables (done-seen winner-seen done-valid winner-valid held offered count)
  :bindings ((phase 21) (clear 0) (locked 1) (fail 0) (upstream 0) (child-fault 0))
  :outputs (done-ready winner-ready done-transfer winner-transfer completed selected commit append valid release)
  :concl (let* ((done (and (equal done-seen 0) (equal done-valid 1)))
                (win (and (equal winner-seen 0) (equal winner-valid 1)))
                (complete (and (or (equal done-seen 1) done)
                               (or (equal winner-seen 1) win)))
                (choice (if (equal winner-seen 1) held offered)))
           (and (equal done-ready (if (equal done-seen 0) 1 0))
                (equal winner-ready (if (equal winner-seen 0) 1 0))
                (equal done-transfer (if done 1 0)) (equal winner-transfer (if win 1 0))
                (equal completed (if complete 1 0)) (equal selected choice)
                (equal commit (if (and complete (< choice 4019) (< count 2049)) 1 0))
                (equal append 0) (equal valid 0) (equal release 0))))

 (fq468-head-shell-theorem
  fq468-g50-head-terminal-clock-retains-acknowledgements-or-opens-token-hold
  fq468-head-terminal-clock-algebra
  :variables (done-seen winner-seen done-valid winner-valid held offered count generated)
  :bindings ((phase 21) (extra-row 0) (rst-low 1) (rst-rise 1) (rst-after 1)
             (clear 0) (locked 1) (fail 0) (upstream 0) (child-fault 0) (lock-fault 0)
             (watchdog 0) (public-fault 0) (private-fault 0))
  :hyp (implies (and (or (equal done-seen 1) (equal done-valid 1))
                     (or (equal winner-seen 1) (equal winner-valid 1)))
                (and (< count 2049) (< (if (equal winner-seen 1) held offered) 4019)))
  :outputs (next-phase next-count next-fail next-generated next-done-seen next-winner-seen next-held)
  :concl (let* ((have-done (or (equal done-seen 1) (equal done-valid 1)))
                (have-winner (or (equal winner-seen 1) (equal winner-valid 1)))
                (complete (and have-done have-winner))
                (choice (if (equal winner-seen 1) held offered)))
           (and (equal next-phase (if complete 22 21))
                (equal next-count (if complete (+ 1 count) count))
                (equal next-fail 0)
                (equal next-generated (if complete choice generated))
                (equal next-done-seen (if (and (not complete) have-done) 1 0))
                (equal next-winner-seen (if (and (not complete) have-winner) 1 0))
                (equal next-held (if (and (equal winner-seen 0) (equal winner-valid 1)) offered held)))))

 (fq468-head-shell-theorem
  fq468-g50-head-public-token-holds-and-retires-without-a-second-append
  fq468-head-token-hold-algebra
  :variables (count generated ready)
  :bindings ((phase 22) (rst-low 1) (rst-rise 1) (rst-after 1)
             (clear 0) (locked 1) (fail 0) (upstream 0) (child-fault 0) (lock-fault 0)
             (watchdog 0) (public-fault 0) (private-fault 0))
  :outputs (valid token release commit append done-transfer winner-transfer
            next-phase next-count next-fail next-generated)
  :concl (and (equal valid 1) (equal token generated) (equal release ready)
              (equal commit 0) (equal append 0)
              (equal done-transfer 0) (equal winner-transfer 0)
              (equal next-phase (if (equal ready 1) 0 22))
              (equal next-count count) (equal next-generated generated) (equal next-fail 0)))

 (fq468-head-shell-theorem
  fq468-g50-head-canceled-terminal-clock-disables-tape-admissions fq468-head-canceled-terminal-algebra
  :variables (clear fail child-fault upstream done-seen winner-seen)
  :bindings ((phase 21))
  :hyp (and (or (equal clear 1) (equal fail 1) (equal child-fault 1) (equal upstream 1))
            (not (and (equal done-seen 1) (equal winner-seen 1))))
  :outputs (done-ready winner-ready done-transfer winner-transfer commit append valid)
  :concl (and (equal done-ready 0) (equal winner-ready 0)
              (equal done-transfer 0) (equal winner-transfer 0)
              (equal commit 0) (equal append 0) (equal valid 0))))
