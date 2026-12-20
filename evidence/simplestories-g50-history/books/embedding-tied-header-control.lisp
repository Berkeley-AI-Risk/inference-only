(in-package "SV")

(include-book "embedding-group-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-tied-header-control-view ()
  (let ((path "u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader."))
    `(defsvtv$ fq468-tied-header-control :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low
         :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string path "reset_n") reset :cond reset-test :output reset-seen)
          (,(concatenate 'string path "clear_i") clear :cond clear-test :output clear-seen)
          (,(concatenate 'string path "state_q") phase :cond phase-test :output phase-seen)
          (,(concatenate 'string path "owner_q") owner :cond owner-test :output owner-seen)
          (,(concatenate 'string path "fail_closed_q") fail :cond fail-test :output fail-seen)
          (,(concatenate 'string path "meta_fail") meta-fail :cond meta-fail-test :output meta-fail-seen)
          (,(concatenate 'string path "upstream_fail_closed_i") upstream :cond upstream-test :output upstream-seen)
          (,(concatenate 'string path "private_word_rsp_valid_i") response :cond response-test :output response-seen)
          (,(concatenate 'string path "layer_q") layer :cond layer-test :output layer-seen)
          (,(concatenate 'string path "job_q") job :cond job-test :output job-seen)
          (,(concatenate 'string path "group_q") group :cond group-test :output group-seen)
          (,(concatenate 'string path "valid_lanes_q") lanes :cond lanes-test :output lanes-seen)
          (,(concatenate 'string path "metadata_count_q") count :cond count-test :output count-seen)
          (,(concatenate 'string path "meta_start_ready") child-ready :cond child-ready-test :output child-ready-seen)
          (,(concatenate 'string path "meta_metadata_valid") row-valid :cond row-valid-test :output row-valid-seen)
          (,(concatenate 'string path "meta_done_valid") done-valid :cond done-valid-test :output done-valid-seen)
          (,(concatenate 'string path "meta_row_index") row :cond row-test :output row-seen)
          (,(concatenate 'string path "meta_last") last :cond last-test :output last-seen)
          (,(concatenate 'string path "meta_multiplier") multiplier :cond multiplier-test :output multiplier-seen))
         :outputs
         ((,(concatenate 'string path "meta_start_valid") child-start)
          (,(concatenate 'string path "meta_metadata_ready") row-ready)
          (,(concatenate 'string path "metadata_transfer") take-row)
          (,(concatenate 'string path "meta_done_ready") done-ready)
          (,(concatenate 'string path "meta_done_transfer") take-done)
          (,(concatenate 'string path "group_valid_o") header-valid)
          (,(concatenate 'string path "group_layer_o") header-layer)
          (,(concatenate 'string path "group_job_o") header-job)
          (,(concatenate 'string path "group_index_o") header-group)
          (,(concatenate 'string path "group_valid_lanes_o") header-lanes)))
        (:label rise
         :inputs (("core_clk_i" 1))
         :overrides
         ((,(concatenate 'string path "reset_n") rise-reset :cond rise-reset-test :output rise-reset-seen)
          (,(concatenate 'string path "clear_i") rise-clear :cond rise-clear-test :output rise-clear-seen)
          (,(concatenate 'string path "metadata_transfer") rise-take-row :cond rise-take-row-test :output rise-take-row-seen)
          (,(concatenate 'string path "meta_done_transfer") rise-take-done :cond rise-take-done-test :output rise-take-done-seen)
          (,(concatenate 'string path "meta_start_valid") rise-child-start :cond rise-child-start-test :output rise-child-start-seen)
          (,(concatenate 'string path "meta_start_ready") rise-child-ready :cond rise-child-ready-test :output rise-child-ready-seen)))
        (:label after
         :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string path "reset_n") after-reset :cond after-reset-test :output after-reset-seen))
         :outputs
         ((,(concatenate 'string path "state_q") next-phase)
          (,(concatenate 'string path "owner_q") next-owner)
          (,(concatenate 'string path "metadata_count_q") next-count)
          (,(concatenate 'string path "fail_closed_q") next-fail)
          (,(concatenate 'string path "layer_q") next-layer)
          (,(concatenate 'string path "job_q") next-job)
          (,(concatenate 'string path "group_q") next-group)
          (,(concatenate 'string path "valid_lanes_q") next-lanes)))))))

(fq468-define-tied-header-control-view)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-tied-header-control-data)
 (make-event
  '(def-svtv-refinement fq468-tied-header-control fq468-tied-header-control-data
    :svtv-spec fq468-tied-header-control-spec :inclusive-overridekeys t
    :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-tied-header-idle-count-algebra
    :svtv fq468-tied-header-control :svtv-spec fq468-tied-header-control-spec
    :input-vars () :spec-override-vars () :override-vars ()
    :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1) (clear 0)
                            (rise-clear 0) (phase 0) (owner 0)
                            (fail 0) (meta-fail 0) (upstream 0) (response 0))
    :output-vars (next-count)
    :concl (equal next-count 0)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-tied-group-idle-initializes-the-metadata-count
    :svtv-spec-thmname fq468-tied-header-idle-count-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-tied-header-start-algebra
    :svtv fq468-tied-header-control :svtv-spec fq468-tied-header-control-spec
    :input-vars () :spec-override-vars () :override-vars (child-ready count layer job group lanes)
    :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1) (clear 0)
                            (rise-clear 0) (phase 1) (owner 1)
                            (fail 0) (meta-fail 0) (upstream 0)
                            (rise-child-start 1) (rise-child-ready child-ready))
    :unsigned-byte-hyps t
    :output-vars (child-start next-phase next-owner next-count next-fail next-layer next-job next-group next-lanes)
    :concl (and (equal child-start 1)
                (equal next-phase (if (equal child-ready 1) 2 1))
                (equal next-owner 1) (equal next-count count) (equal next-fail 0)
                (equal next-layer layer) (equal next-job job)
                (equal next-group group) (equal next-lanes lanes))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-tied-group-starts-metadata-on-the-owned-child-handshake
    :svtv-spec-thmname fq468-tied-header-start-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-tied-header-run-algebra
    :svtv fq468-tied-header-control :svtv-spec fq468-tied-header-control-spec
    :input-vars () :spec-override-vars ()
    :override-vars (row-valid done-valid count layer job group lanes row last multiplier)
    :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1) (clear 0)
                            (rise-clear 0) (phase 2) (owner 1)
                            (fail 0) (meta-fail 0) (upstream 0)
                            (rise-take-row row-valid)
                            (rise-take-done (if (equal count lanes) done-valid 0)))
    :unsigned-byte-hyps t
    :output-vars (row-ready take-row done-ready take-done
                  next-phase next-owner next-count next-fail next-layer next-job next-group next-lanes)
    :hyp (and (<= count lanes) (<= lanes 64)
              (implies (equal row-valid 1)
                       (and (< count lanes) (equal row (+ (* 64 group) count))
                            (equal last (if (equal (+ 1 count) lanes) 1 0))
                            (< 0 multiplier) (< multiplier 32768))))
    :concl
    (let ((done (if (equal count lanes) done-valid 0)))
      (and (equal row-ready 1) (equal take-row row-valid)
           (equal done-ready (if (equal count lanes) 1 0)) (equal take-done done)
           (equal next-phase (if (equal done 1) 3 2))
           (equal next-owner (if (equal done 1) 0 1))
           (equal next-count (+ count row-valid)) (equal next-fail 0)
           (equal next-layer layer) (equal next-job job)
           (equal next-group group) (equal next-lanes lanes)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-tied-group-counts-accepted-metadata-and-opens-header-after-done
    :svtv-spec-thmname fq468-tied-header-run-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-tied-header-publish-algebra
    :svtv fq468-tied-header-control :svtv-spec fq468-tied-header-control-spec
    :input-vars () :spec-override-vars () :override-vars (clear fail meta-fail upstream layer job group lanes)
    :override-var-bindings ((phase 3))
    :unsigned-byte-hyps t
    :output-vars (header-valid header-layer header-job header-group header-lanes)
    :concl
    (let ((live (and (equal clear 0) (equal fail 0) (equal meta-fail 0) (equal upstream 0))))
      (and (equal header-valid (if live 1 0)) (equal header-layer (if live layer 0))
           (equal header-job (if live job 0)) (equal header-group (if live group 0))
           (equal header-lanes (if live lanes 0))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-tied-group-header-exposes-the-installed-descriptor-while-live
    :svtv-spec-thmname fq468-tied-header-publish-algebra
    :eliminate-override-vars :all :rule-classes nil)))
