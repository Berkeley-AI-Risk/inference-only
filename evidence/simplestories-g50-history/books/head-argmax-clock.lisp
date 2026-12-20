(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-head-argmax-clock ()
  (let* ((p "u_machine.u_machine.u_token_shell.u_exact_argmax.")
         (rst (concatenate 'string p "reset_n")))
    `(defsvtv$ fq468-head-argmax-clock :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,rst rst-low :cond rl-c :output rl-seen)
          (,(concatenate 'string p "state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string p "expected_row_q") row :cond row-c :output row-seen)
          (,(concatenate 'string p "best_valid_q") best-valid :cond bv-c :output bv-seen)
          (,(concatenate 'string p "best_token_q") best-id :cond bi-c :output bi-seen)
          (,(concatenate 'string p "best_scaled_q") best-score :cond bs-c :output bs-seen)
          (,(concatenate 'string p "best_exponent_q") best-exp :cond bx-c :output bx-seen)
          (,(concatenate 'string p "row_zero_exponent_q") row-zero :cond base-c :output base-seen)
          (,(concatenate 'string p "pending_token_q") pending-id :cond pi-c :output pi-seen)
          (,(concatenate 'string p "pending_scaled_q") pending-score :cond ps-c :output ps-seen)
          (,(concatenate 'string p "pending_exponent_q") pending-exp :cond px-c :output px-seen)
          (,(concatenate 'string p "fail_q") fault :cond fault-c :output fault-seen)
          (,(concatenate 'string p "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string p "model_locked_i") locked :cond lock-c :output lock-seen)
          (,(concatenate 'string p "upstream_fail_closed_i") upstream :cond up-c :output up-seen)
          (,(concatenate 'string p "start_valid_i") start :cond start-c :output start-seen)
          (,(concatenate 'string p "row_valid_i") row-valid :cond valid-c :output valid-seen)
          (,(concatenate 'string p "row_index_i") row-index :cond index-c :output index-seen)
          (,(concatenate 'string p "row_scaled_raw_i") row-score :cond score-c :output score-seen)
          (,(concatenate 'string p "row_source_exponent_i") row-exp :cond exp-c :output exp-seen)
          (,(concatenate 'string p "row_last_i") last :cond last-c :output last-seen)
          (,(concatenate 'string p "row_better") better :cond better-c :output better-seen)
          (,(concatenate 'string p "winner_ready_i") winner-ready :cond wr-c :output wr-seen))
         :outputs
         ((,(concatenate 'string p "start_ready_o") start-ready)
          (,(concatenate 'string p "row_ready_o") row-ready)
          (,(concatenate 'string p "row_fire") row-fire)
          (,(concatenate 'string p "row_legal") row-legal)
          (,(concatenate 'string p "winner_valid_o") winner-valid)
          (,(concatenate 'string p "winner_token_id_o") winner-id)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,rst rst-rise :cond rr-c :output rr-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,rst rst-after :cond ra-c :output ra-seen))
         :outputs
         ((,(concatenate 'string p "state_q") next-phase)
          (,(concatenate 'string p "expected_row_q") next-row)
          (,(concatenate 'string p "best_valid_q") next-valid)
          (,(concatenate 'string p "best_token_q") next-id)
          (,(concatenate 'string p "best_scaled_q") next-score)
          (,(concatenate 'string p "best_exponent_q") next-exp)
          (,(concatenate 'string p "pending_token_q") next-pending-id)
          (,(concatenate 'string p "pending_scaled_q") next-pending-score)
          (,(concatenate 'string p "pending_exponent_q") next-pending-exp)
          (,(concatenate 'string p "row_zero_exponent_q") next-base)
          (,(concatenate 'string p "fail_q") next-fault)))))))

(fq468-define-head-argmax-clock)

(defmacro fq468-head-clock-theorem (name local-name
                                    &key variables bindings outputs (hyp 't) concl)
  `(progn
     (make-event
      '(def-svtv-generalized-thm ,local-name
         :svtv fq468-head-argmax-clock :svtv-spec fq468-head-argmax-clock-spec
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
 (def-svtv-data-export fq468-head-argmax-clock-data)
 (make-event
  '(def-svtv-refinement fq468-head-argmax-clock fq468-head-argmax-clock-data
     :svtv-spec fq468-head-argmax-clock-spec :inclusive-overridekeys t
     :fsm g50-candidate-board-fsm))

 (fq468-head-clock-theorem
  fq468-g50-head-start-opens-an-empty-ordered-scan fq468-head-start-algebra
  :bindings ((rst-low 1) (rst-rise 1) (rst-after 1) (phase 0)
             (locked 1) (upstream 0) (fault 0) (clear 0) (start 1))
  :outputs (start-ready next-phase next-row next-valid next-base)
  :concl (and (equal start-ready 1) (equal next-phase 1) (equal next-row 0)
              (equal next-valid 0) (equal next-base 0)))

 (fq468-head-clock-theorem
  fq468-g50-head-row-legality-is-exact-order-tail-and-basis fq468-head-legal-row-algebra
  :variables (row row-zero row-index row-exp last)
  :outputs (row-legal)
  :concl (equal row-legal
                (if (and (equal row-index row)
                         (equal last (if (equal row 4018) 1 0))
                         (or (equal row 0)
                             (member-equal (- (logext 8 row-zero) (logext 8 row-exp)) '(0 1 2))))
                    1 0)))

 (fq468-head-clock-theorem
  fq468-g50-head-rows-keep-the-incumbent-until-compare fq468-head-row-clock-algebra
  :variables (row row-zero row-valid row-index row-exp last best-valid best-id best-score best-exp)
  :bindings ((rst-low 1) (rst-rise 1) (rst-after 1) (phase 1)
             (locked 1) (upstream 0) (fault 0) (clear 0))
  :outputs (row-ready row-fire row-legal next-phase next-row next-valid next-id next-score next-exp next-base next-fault)
  :concl (and (equal row-ready 1) (equal row-fire row-valid)
              (equal next-row row) (equal next-valid best-valid)
              (equal next-id best-id) (equal next-score best-score) (equal next-exp best-exp)
              (equal next-base row-zero)
              (equal next-phase (cond ((equal row-valid 0) 1) ((equal row-legal 1) 4) (t 3)))
              (equal next-fault (if (and (equal row-valid 1) (equal row-legal 0)) 1 0))))

 (fq468-head-clock-theorem
  fq468-g50-head-row-transfer-captures-the-exact-pending-tuple fq468-head-row-capture-algebra
  :variables (row-index row-score row-exp)
  :bindings ((rst-low 1) (rst-rise 1) (rst-after 1) (phase 1) (row-valid 1)
             (locked 1) (upstream 0) (fault 0) (clear 0))
  :outputs (row-fire next-pending-id next-pending-score next-pending-exp)
  :concl (and (equal row-fire 1)
              (equal next-pending-id (loghead 12 row-index))
              (equal next-pending-score row-score)
              (equal next-pending-exp row-exp)))

 (fq468-head-clock-theorem
  fq468-g50-head-compare-closes-the-row-input fq468-head-compare-ready-algebra
  :bindings ((phase 4))
  :outputs (row-ready row-fire)
  :concl (and (equal row-ready 0) (equal row-fire 0)))

 (fq468-head-clock-theorem
  fq468-g50-head-owned-compare-retires-one-row fq468-head-compare-clock-algebra
  :variables (row row-zero best-valid best-id best-score best-exp pending-id pending-score pending-exp better)
  :bindings ((rst-low 1) (rst-rise 1) (rst-after 1) (phase 4)
             (locked 1) (upstream 0) (fault 0) (clear 0))
  :hyp (< row 4019)
  :outputs (row-ready row-fire next-phase next-row next-valid next-id next-score next-exp next-base)
  :concl (and (equal row-ready 0) (equal row-fire 0)
              (equal next-base (if (equal row 0) pending-exp row-zero))
              (equal next-valid (if (equal better 1) 1 best-valid))
              (equal next-id (if (equal better 1) pending-id best-id))
              (equal next-score (if (equal better 1) pending-score best-score))
              (equal next-exp (if (equal better 1) pending-exp best-exp))
              (equal next-phase (if (equal row 4018) 2 1))
              (equal next-row (if (equal row 4018) 0 (+ 1 row)))))

 (fq468-head-clock-theorem
  fq468-g50-head-winner-is-held-until-ready fq468-head-winner-clock-algebra
  :variables (best-id best-score best-exp winner-ready)
  :bindings ((rst-low 1) (rst-rise 1) (rst-after 1) (phase 2)
             (locked 1) (upstream 0) (fault 0) (clear 0) (best-valid 1))
  :outputs (row-ready winner-valid winner-id next-phase next-valid next-id next-score next-exp)
  :concl (and (equal row-ready 0) (equal winner-valid 1) (equal winner-id best-id)
              (equal next-phase (if (equal winner-ready 1) 0 2))
              (equal next-valid 1) (equal next-id best-id)
              (equal next-score best-score) (equal next-exp best-exp)))

 (fq468-head-clock-theorem
  fq468-g50-head-clear-revokes-pending-and-winner fq468-head-clear-algebra
  :variables (phase)
  :bindings ((rst-low 1) (rst-rise 1) (rst-after 1)
             (locked 1) (upstream 0) (fault 0) (clear 1))
  :hyp (not (equal phase 3))
  :outputs (start-ready row-ready winner-valid next-phase next-row next-valid next-base next-fault)
  :concl (and (equal start-ready 0) (equal row-ready 0) (equal winner-valid 0)
              (equal next-phase 0) (equal next-row 0) (equal next-valid 0)
              (equal next-base 0) (equal next-fault 0))))
