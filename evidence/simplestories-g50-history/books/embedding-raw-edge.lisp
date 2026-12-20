(in-package "SV")

(include-book "embedding-memory-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defsvtv$ fq468-embedding-raw-edge :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low
   :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_machine.u_token_shell.u_fixed_embedding.token_lane" lane :cond lane-test :output lane-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.group_weight_data" beat :cond beat-test :output beat-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.group_row_exponents" exponents :cond exponents-test :output exponents-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.group_row_multipliers" multipliers :cond multipliers-test :output multipliers-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.selected_coefficient" coefficient :cond coefficient-test :output coefficient-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.selected_header_exponent" header-exponent :cond header-exponent-test :output header-exponent-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.selected_header_multiplier" header-multiplier :cond header-multiplier-test :output header-multiplier-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.row_exponent_q" exponent :cond exponent-test :output exponent-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.row_multiplier_q" multiplier :cond multiplier-test :output multiplier-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.state_q" phase :cond phase-test :output phase-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.column_q" column :cond column-test :output column-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.group_valid" header-valid :cond header-valid-test :output header-valid-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.header_legal" header-legal :cond header-legal-test :output header-legal-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.group_ready" header-ready :cond header-ready-test :output header-ready-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.group_weight_valid" valid :cond valid-test :output valid-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.norm_input_ready" ready :cond ready-test :output ready-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.start_valid_i" start :cond start-test :output start-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.fail_closed_o" failed :cond failed-test :output failed-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.fail_q" fail :cond fail-test :output fail-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.group_fault" group-fault :cond group-fault-test :output group-fault-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.norm_fault" norm-fault :cond norm-fault-test :output norm-fault-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.upstream_fault_i" upstream :cond upstream-test :output upstream-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.aggregate_fault" fault :cond fault-test :output fault-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.clear_i" clear :cond clear-test :output clear-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.rst_n" reset :cond reset-test :output reset-seen))
   :outputs
   (("u_machine.u_machine.u_token_shell.u_fixed_embedding.group_weight_ready" weight-ready)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_embedding_normalizer.input_valid_i" norm-valid)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_embedding_normalizer.input_row_index_i" norm-row)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_embedding_normalizer.input_raw_i" norm-word)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_embedding_normalizer.input_source_exponent_i" norm-exponent)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_embedding_normalizer.input_last_i" norm-last)))
  (:label rising
   :inputs (("core_clk_i" 1))
   :overrides
   (("u_machine.u_machine.u_token_shell.u_fixed_embedding.rst_n" rise-reset :cond rise-reset-test :output rise-reset-seen)))
  (:label after
   :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_machine.u_token_shell.u_fixed_embedding.rst_n" after-reset :cond after-reset-test :output after-reset-seen))
   :outputs
   (("u_machine.u_machine.u_token_shell.u_fixed_embedding.state_q" next-phase)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.row_exponent_q" next-exponent)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.row_multiplier_q" next-multiplier)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.column_q" next-column)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-embedding-raw-data)
 (make-event '(def-svtv-refinement fq468-embedding-raw-edge fq468-embedding-raw-data
              :svtv-spec fq468-embedding-raw-spec :inclusive-overridekeys t
              :fsm g50-candidate-board-fsm))

 (make-event
  '(def-svtv-generalized-thm fq468-embedding-lane-fields-algebra
    :svtv fq468-embedding-raw-edge :svtv-spec fq468-embedding-raw-spec
    :input-vars () :spec-override-vars () :override-vars (lane beat exponents multipliers)
    :unsigned-byte-hyps t :output-vars (coefficient-seen header-exponent-seen header-multiplier-seen)
    :concl (and (equal coefficient-seen (loghead 10 (logtail (* 10 lane) beat)))
                (equal header-exponent-seen (loghead 8 (logtail (* 8 lane) exponents)))
                (equal header-multiplier-seen (loghead 16 (logtail (* 16 lane) multipliers))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-embedding-selects-one-coefficient-and-header-lane
    :svtv-spec-thmname fq468-embedding-lane-fields-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-embedding-latch-header-algebra
    :svtv fq468-embedding-raw-edge :svtv-spec fq468-embedding-raw-spec
    :input-vars () :spec-override-vars () :override-vars (header-exponent header-multiplier)
    :override-var-bindings ((phase 2) (start 0) (header-valid 1) (header-legal 1) (header-ready 1) (failed 0)
                            (fail 0) (group-fault 0) (norm-fault 0) (upstream 0)
                            (fault 0) (clear 0) (reset 1) (rise-reset 1) (after-reset 1))
    :unsigned-byte-hyps t :output-vars (next-phase next-exponent next-multiplier next-column)
    :concl (and (equal next-phase 3)
                (equal next-exponent header-exponent) (equal next-multiplier header-multiplier)
                (equal next-column 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-embedding-header-acceptance-registers-the-selected-fields
    :svtv-spec-thmname fq468-embedding-latch-header-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-embedding-raw-product-algebra
    :svtv fq468-embedding-raw-edge :svtv-spec fq468-embedding-raw-spec
    :input-vars () :spec-override-vars () :override-vars (lane beat multiplier exponent column ready)
    :override-var-bindings ((phase 4) (valid 1) (failed 0) (clear 0)
                            (fail 0) (group-fault 0) (norm-fault 0) (upstream 0))
    :unsigned-byte-hyps t :output-vars (norm-valid norm-row norm-word norm-exponent norm-last weight-ready)
    :hyp (not (equal (loghead 10 (logtail (* 10 lane) beat)) 512))
    :concl (and (equal norm-valid 1) (equal weight-ready ready)
                (equal norm-row column)
                (equal norm-word
                       (loghead 50 (* (logext 10 (logtail (* 10 lane) beat)) multiplier)))
                (equal norm-exponent (loghead 8 (- exponent 15)))
                (equal norm-last (if (equal column 255) 1 0)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-embedding-normalizer-receives-the-selected-weight-product
    :svtv-spec-thmname fq468-embedding-raw-product-algebra
    :eliminate-override-vars :all :rule-classes nil)))
