(in-package "SV")

(include-book "embedding-raw-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "centaur/sv/svtv/override-part-selects" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defun fq468-tied-header-cell (width lane packed)
  (4vec-part-select (* width (- 63 lane)) width packed))

; Keep the selected fields named while transporting the guard to the FSM.
(defund fq468-tied-header-selected-fields-match (lane exp-hi exp-lo mul-hi mul-lo exponent multiplier)
  (and (equal (fq468-tied-header-cell 8 lane (4vec exp-hi exp-lo)) exponent)
       (equal (fq468-tied-header-cell 16 lane (4vec mul-hi mul-lo)) multiplier)))

(defmacro fq468-define-tied-header-storage-view ()
  (let* ((embedding "u_machine.u_machine.u_token_shell.u_fixed_embedding.")
         (group (concatenate 'string embedding "u_tied_group_reader.")))
    `(defsvtv$ fq468-tied-header-storage :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low
         :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string group "reset_n") reset :cond reset-test :output reset-seen)
          (,(concatenate 'string group "metadata_transfer") take-row :cond take-row-test :output take-row-seen)
          (,(concatenate 'string group "metadata_count_q") count :cond count-test :output count-seen)
          (,(concatenate 'string group "meta_exponent") exponent :cond exponent-test :output exponent-seen)
          (,(concatenate 'string group "meta_multiplier") multiplier :cond multiplier-test :output multiplier-seen)
          (,(concatenate 'string group "row_exponent_q") exponent-ram :cond exponent-ram-test :output exponent-ram-seen)
          (,(concatenate 'string group "row_multiplier_q") multiplier-ram :cond multiplier-ram-test :output multiplier-ram-seen)
          (,(concatenate 'string group "group_valid_o") header-valid :cond header-valid-test :output header-valid-seen)
          (,(concatenate 'string group "valid_lanes_q") lanes :cond lanes-test :output lanes-seen)
          (,(concatenate 'string embedding "token_lane") lane :cond lane-test :output lane-seen))
         :outputs
         ((,(concatenate 'string embedding "selected_header_exponent") selected-exponent)
          (,(concatenate 'string embedding "selected_header_multiplier") selected-multiplier)))
        (:label rise
         :inputs (("core_clk_i" 1))
         :overrides
         ((,(concatenate 'string group "reset_n") rise-reset :cond rise-reset-test :output rise-reset-seen)
          (,(concatenate 'string group "metadata_transfer") rise-take-row :cond rise-take-row-test :output rise-take-row-seen)
          (,(concatenate 'string group "metadata_count_q") rise-count :cond rise-count-test :output rise-count-seen)
          (,(concatenate 'string group "meta_exponent") rise-exponent :cond rise-exponent-test :output rise-exponent-seen)
          (,(concatenate 'string group "meta_multiplier") rise-multiplier :cond rise-multiplier-test :output rise-multiplier-seen)))
        (:label after
         :inputs (("core_clk_i" 0))
         :outputs
         ((,(concatenate 'string group "row_exponent_q") next-exponent-ram)
          (,(concatenate 'string group "row_multiplier_q") next-multiplier-ram)))))))

(fq468-define-tied-header-storage-view)

(defmacro fq468-define-tied-header-guard-view ()
  (let* ((path "u_machine.u_machine.u_token_shell.u_fixed_embedding.")
         (reader (concatenate 'string path "u_tied_group_reader.")))
    `(defsvtv$ fq468-tied-header-guard :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label sample
         :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string path "token_group") token-group :cond token-group-test :output token-group-seen)
          (,(concatenate 'string path "token_lane") lane :cond lane-test :output lane-seen)
          (,(concatenate 'string path "state_q") phase :cond phase-test :output phase-seen)
          (,(concatenate 'string path "clear_i") clear :cond clear-test :output clear-seen)
          (,(concatenate 'string path "fail_q") fail :cond fail-test :output fail-seen)
          (,(concatenate 'string path "group_fault") group-fault :cond group-fault-test :output group-fault-seen)
          (,(concatenate 'string path "norm_fault") norm-fault :cond norm-fault-test :output norm-fault-seen)
          (,(concatenate 'string path "upstream_fault_i") upstream :cond upstream-test :output upstream-seen)
          (,(concatenate 'string reader "state_q") reader-phase :cond reader-phase-test :output reader-phase-seen)
          (,(concatenate 'string reader "fail_closed_q") reader-fail :cond reader-fail-test :output reader-fail-seen)
          (,(concatenate 'string reader "meta_fail") reader-meta-fail :cond reader-meta-fail-test :output reader-meta-fail-seen)
          (,(concatenate 'string reader "upstream_fail_closed_i") reader-upstream :cond reader-upstream-test :output reader-upstream-seen)
          (,(concatenate 'string reader "layer_q") layer :cond layer-test :output layer-registered-seen)
          (,(concatenate 'string reader "job_q") job :cond job-test :output job-registered-seen)
          (,(concatenate 'string reader "group_q") group :cond group-test :output group-registered-seen)
          (,(concatenate 'string reader "valid_lanes_q") lanes :cond lanes-test :output lanes-registered-seen)
          (,(concatenate 'string reader "group_valid_o") header-valid :cond header-valid-test :output header-valid-seen)
          (,(concatenate 'string reader "row_exponent_q") exponent-ram :cond exponent-ram-test :output exponent-ram-seen)
          (,(concatenate 'string reader "row_multiplier_q") multiplier-ram :cond multiplier-ram-test :output multiplier-ram-seen))
         :outputs
         ((,(concatenate 'string path "token_q") token-seen)
          (,(concatenate 'string path "group_layer") layer-seen)
          (,(concatenate 'string path "group_job") job-seen)
          (,(concatenate 'string path "group_index") group-seen)
          (,(concatenate 'string path "group_valid_lanes") lanes-seen)
          (,(concatenate 'string path "fail_closed_o") failed-seen)
          (,(concatenate 'string path "selected_header_exponent") exponent-seen)
          (,(concatenate 'string path "selected_header_multiplier") multiplier-seen)
          (,(concatenate 'string path "header_legal") legal)
          (,(concatenate 'string path "group_ready") ready)))))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-tied-header-storage-data)
 (make-event
  '(def-svtv-refinement fq468-tied-header-storage fq468-tied-header-storage-data
    :svtv-spec fq468-tied-header-storage-spec :inclusive-overridekeys t
    :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-tied-header-write-algebra
    :svtv fq468-tied-header-storage :svtv-spec fq468-tied-header-storage-spec
    :input-vars () :spec-override-vars () :override-vars (count exponent multiplier)
    :override-var-bindings ((reset 1) (rise-reset 1) (take-row 1) (rise-take-row 1)
                            (rise-count count) (rise-exponent exponent) (rise-multiplier multiplier))
    :unsigned-byte-hyps t :output-vars (next-exponent-ram next-multiplier-ram)
    :output-parts ((4vec-part-select (* 8 (- 63 count)) 8 next-exponent-ram)
                   (4vec-part-select (* 16 (- 63 count)) 16 next-multiplier-ram))
    :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
    :hyp (< count 64)
    :concl (and (equal (4vec-part-select (* 8 (- 63 count)) 8 next-exponent-ram) exponent)
                (equal (4vec-part-select (* 16 (- 63 count)) 16 next-multiplier-ram) multiplier))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-accepted-metadata-row-writes-its-exponent-and-multiplier-cells
    :svtv-spec-thmname fq468-tied-header-write-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-tied-header-hold-algebra
    :svtv fq468-tied-header-storage :svtv-spec fq468-tied-header-storage-spec
    :input-vars () :spec-override-vars () :override-vars (count take-row)
    :override-var-bindings ((reset 1) (rise-reset 1) (rise-take-row take-row) (rise-count count)
                            (exponent-ram (4vec exp-hi exp-lo)) (multiplier-ram (4vec mul-hi mul-lo)))
    :lemma-svtv-run-args (:boolvars nil)
    :unsigned-byte-hyps t :output-vars (next-exponent-ram next-multiplier-ram)
    :output-parts ((4vec-part-select (* 8 (- 63 lane)) 8 next-exponent-ram)
                   (4vec-part-select (* 16 (- 63 lane)) 16 next-multiplier-ram))
    :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
    :hyp (and (unsigned-byte-p 6 lane) (or (equal take-row 0) (not (equal lane (loghead 6 count))))
              (unsigned-byte-p 512 exp-hi) (unsigned-byte-p 512 exp-lo)
              (unsigned-byte-p 1024 mul-hi) (unsigned-byte-p 1024 mul-lo)
              (integerp (fq468-tied-header-cell 8 lane (4vec exp-hi exp-lo)))
              (integerp (fq468-tied-header-cell 16 lane (4vec mul-hi mul-lo))))
    :concl (and (equal (4vec-part-select (* 8 (- 63 lane)) 8 next-exponent-ram)
                       (fq468-tied-header-cell 8 lane (4vec exp-hi exp-lo)))
                (equal (4vec-part-select (* 16 (- 63 lane)) 16 next-multiplier-ram)
                       (fq468-tied-header-cell 16 lane (4vec mul-hi mul-lo))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-metadata-row-write-preserves-other-defined-header-cells
    :svtv-spec-thmname fq468-tied-header-hold-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-tied-header-select-algebra
    :svtv fq468-tied-header-storage :svtv-spec fq468-tied-header-storage-spec
    :input-vars () :spec-override-vars () :override-vars (lane lanes)
    :override-var-bindings ((header-valid 1) (exponent-ram (4vec exp-hi exp-lo)) (multiplier-ram (4vec mul-hi mul-lo)))
    :lemma-svtv-run-args (:boolvars nil)
    :unsigned-byte-hyps t :output-vars (selected-exponent selected-multiplier)
    :hyp (and (< lane lanes)
              (unsigned-byte-p 512 exp-hi) (unsigned-byte-p 512 exp-lo)
              (unsigned-byte-p 1024 mul-hi) (unsigned-byte-p 1024 mul-lo)
              (integerp (fq468-tied-header-cell 8 lane (4vec exp-hi exp-lo)))
              (integerp (fq468-tied-header-cell 16 lane (4vec mul-hi mul-lo))))
    :concl (and (equal selected-exponent (fq468-tied-header-cell 8 lane (4vec exp-hi exp-lo)))
                (equal selected-multiplier (fq468-tied-header-cell 16 lane (4vec mul-hi mul-lo))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-embedding-header-selects-the-stored-fields-of-its-token-lane
    :svtv-spec-thmname fq468-tied-header-select-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (fq468-define-tied-header-guard-view)
 (def-svtv-data-export fq468-tied-header-guard-data)
 (make-event
  '(def-svtv-refinement fq468-tied-header-guard fq468-tied-header-guard-data
    :svtv-spec fq468-tied-header-guard-spec :inclusive-overridekeys t
    :fsm g50-candidate-board-fsm))
 (local (in-theory (enable fq468-tied-header-selected-fields-match)))
 (make-event
  '(def-svtv-generalized-thm fq468-tied-header-guard-algebra
    :svtv fq468-tied-header-guard :svtv-spec fq468-tied-header-guard-spec
    :input-vars () :spec-override-vars () :override-vars (token-group lane group lanes)
    :override-var-bindings ((phase 2) (clear 0) (fail 0) (group-fault 0) (norm-fault 0) (upstream 0)
                            (reader-phase 3) (reader-fail 0) (reader-meta-fail 0) (reader-upstream 0)
                            (layer 7) (job 7) (header-valid 1)
                            (exponent-ram (4vec exp-hi exp-lo)) (multiplier-ram (4vec mul-hi mul-lo)))
    :lemma-svtv-run-args (:boolvars nil)
    :unsigned-byte-hyps t :output-vars (legal ready exponent-seen multiplier-seen)
    :hyp (and (equal group token-group) (< lane lanes)
                (unsigned-byte-p 512 exp-hi) (unsigned-byte-p 512 exp-lo)
                (unsigned-byte-p 1024 mul-hi) (unsigned-byte-p 1024 mul-lo)
                (unsigned-byte-p 8 exponent) (unsigned-byte-p 16 multiplier)
                (fq468-tied-header-selected-fields-match lane exp-hi exp-lo mul-hi mul-lo exponent multiplier)
                (<= -12 (logext 8 exponent)) (<= (logext 8 exponent) -10)
                (< 0 multiplier) (< multiplier 32768))
    :concl (and (equal legal 1) (equal ready 1)
                (equal exponent-seen exponent) (equal multiplier-seen multiplier))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-embedding-header-accepts-the-legal-fields-of-a-matching-tied-group
    :svtv-spec-thmname fq468-tied-header-guard-algebra
    :eliminate-override-vars :all :rule-classes nil)))
