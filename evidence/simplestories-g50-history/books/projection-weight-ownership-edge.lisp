(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

; Before the parent's group run, the group reader is idle or has failed.
; During group run the same property holds once the parent has consumed DONE.
(defund fq468-projection-weight-ownership (parent reader done-seen)
  (implies (or (member-equal parent '(0 1 2 4))
               (and (equal parent 3) (equal done-seen 1)))
           (member-equal reader '(0 7))))

(defmacro fq468-define-projection-weight-ownership ()
  (let* ((p "u_machine.u_machine.u_six_layers.u_datapath.u_projection.")
         (s (concatenate 'string p "u_group_stream."))
         (reset (concatenate 'string p "reset_n")))
    `(defsvtv$ fq468-projection-weight-owner :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,reset reset-low :cond rl-c :output rl-seen)
          (,(concatenate 'string p "state_q") parent :cond pp-c :output pp-seen)
          (,(concatenate 'string p "stream_done_seen_q") done-seen :cond ds-c :output ds-seen)
          (,(concatenate 'string s "state_q") reader :cond sp-c :output sp-seen)
          (,(concatenate 'string p "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string p "model_locked_i") locked :cond lock-c :output lock-seen)
          (,(concatenate 'string p "upstream_fail_closed_i") upstream :cond up-c :output up-seen)
          (,(concatenate 'string p "fail_q") parent-fail :cond pf-c :output pf-seen)
          (,(concatenate 'string s "fail_closed_q") reader-fail :cond sf-c :output sf-seen)
          (,(concatenate 'string s "meta_fail") meta-fail :cond mf-c :output mf-seen)
          (,(concatenate 'string p "engine_fail") engine-fail :cond ef-c :output ef-seen)
          (,(concatenate 'string p "engine_busy") engine-busy :cond eb-c :output eb-seen)
          (,(concatenate 'string p "engine_done_valid") engine-done :cond ed-c :output ed-seen)
          (,(concatenate 'string p "engine_done_seen_q") engine-seen :cond es-c :output es-seen)
          (,(concatenate 'string p "start_valid_i") start :cond start-c :output start-seen)
          (,(concatenate 'string p "incoming_descriptor_valid") descriptor :cond desc-c :output desc-seen)
          (,(concatenate 'string p "activation_valid_i") activation :cond act-c :output act-seen)
          (,(concatenate 'string p "activation_expected_last") last :cond last-c :output last-seen)
          (,(concatenate 'string p "activation_protocol_error") activation-error :cond ae-c :output ae-seen)
          (,(concatenate 'string p "weight_protocol_error") weight-error :cond we-c :output we-seen)
          (,(concatenate 'string p "result_protocol_error") result-error :cond re-c :output re-seen)
          (,(concatenate 'string p "group_retire_protocol_error") retire-error :cond ge-c :output ge-seen)
          (,(concatenate 'string p "group_q") group :cond group-c :output group-seen)
          (,(concatenate 'string p "groups_q") groups :cond groups-c :output groups-seen)
          (,(concatenate 'string p "done_ready_i") done-ready :cond dr-c :output dr-seen)
          (,(concatenate 'string s "private_word_rsp_valid_i") response :cond rsp-c :output rsp-seen)
          (,(concatenate 'string s "private_word_rsp_fault_i") response-fault :cond rf-c :output rf-seen)
          (,(concatenate 'string s "owner_q") owner :cond owner-c :output owner-seen)
          (,(concatenate 'string s "outstanding_words_q") outstanding :cond ow-c :output ow-seen)
          (,(concatenate 'string s "weight_response_accept") response-accept :cond wr-c :output wr-seen)
          (,(concatenate 'string s "outstanding_after_weight_empty") drained :cond drain-c :output drain-seen)
          (,(concatenate 'string s "meta_busy") meta-busy :cond mb-c :output mb-seen)
          (,(concatenate 'string s "accepted_beats_q") accepted :cond accepted-c :output accepted-seen)
          (,(concatenate 'string s "group_beats_q") expected-beats :cond gb-c :output gb-seen)
          (,(concatenate 'string s "issued_words_q") issued :cond issued-c :output issued-seen)
          (,(concatenate 'string s "consumed_words_q") consumed :cond consumed-c :output consumed-seen)
          (,(concatenate 'string s "group_words_q") expected-words :cond gw-c :output gw-seen)
          (,(concatenate 'string s "adapter_pair_boundary") pair-boundary :cond pair-c :output pair-seen)
          (,(concatenate 'string s "descriptor_valid") reader-descriptor :cond sdv-c :output sdv-seen)
          (,(concatenate 'string s "descriptor_beat_base") beat-base :cond bb-c :output bb-seen)
          (,(concatenate 'string s "descriptor_word_base_wide") word-base :cond wb-c :output wb-seen)
          (,(concatenate 'string s "fixed_job_i") offered-job :cond oj-c :output oj-seen)
          (,(concatenate 'string s "descriptor_columns") reader-columns :cond cols-c :output cols-seen)
          (,(concatenate 'string s "meta_start_ready") meta-ready :cond mr-c :output mr-seen)
          (,(concatenate 'string s "metadata_transfer") meta-take :cond mt-c :output mt-seen)
          (,(concatenate 'string s "meta_done_transfer") meta-done :cond md-c :output md-seen)
          (,(concatenate 'string s "metadata_count_q") meta-count :cond count-c :output count-seen)
          (,(concatenate 'string s "valid_lanes_q") lanes :cond lanes-c :output lanes-seen)
          (,(concatenate 'string s "group_q") reader-group :cond sg-c :output sg-seen)
          (,(concatenate 'string s "meta_row_index") meta-row :cond row-c :output row-seen)
          (,(concatenate 'string s "meta_last") meta-last :cond ml-c :output ml-seen)
          (,(concatenate 'string s "meta_multiplier") multiplier :cond mult-c :output mult-seen)
          (,(concatenate 'string s "header_transfer") header-take :cond ht-c :output ht-seen)
          (,(concatenate 'string s "weight_accept") weight-accept :cond wa-c :output wa-seen)
          (,(concatenate 'string s "weight_last_o") weight-last :cond wl-c :output wl-seen))
         :outputs ((,(concatenate 'string p "weight_transfer") weight-take)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,reset reset-rise :cond rr-c :output rr-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,reset reset-after :cond ra-c :output ra-seen))
         :outputs ((,(concatenate 'string p "state_q") next-parent)
                   (,(concatenate 'string p "stream_done_seen_q") next-done-seen)
                   (,(concatenate 'string s "state_q") next-reader)))))))

(fq468-define-projection-weight-ownership)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-projection-weight-owner-data)
 (make-event
  '(def-svtv-refinement fq468-projection-weight-owner fq468-projection-weight-owner-data
     :svtv-spec fq468-projection-weight-owner-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-weight-owner-quiescent-algebra
     :svtv fq468-projection-weight-owner :svtv-spec fq468-projection-weight-owner-spec
     :input-vars () :spec-override-vars () :override-vars (reader)
     :unsigned-byte-hyps t :output-vars (weight-take)
     :hyp (member-equal reader '(0 7))
     :concl (equal weight-take 0)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-quiescent-reader-cannot-transfer-weight
     :svtv-spec-thmname fq468-projection-weight-owner-quiescent-algebra
     :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-weight-owner-reset-algebra
     :svtv fq468-projection-weight-owner :svtv-spec fq468-projection-weight-owner-spec
     :input-vars () :spec-override-vars () :override-vars ()
     :override-var-bindings ((reset-low 0) (reset-rise 0) (reset-after 0))
     :unsigned-byte-hyps t :output-vars (next-parent next-reader next-done-seen)
     :concl (and (equal next-parent 0) (equal next-reader 0) (equal next-done-seen 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-reset-establishes-weight-ownership
     :svtv-spec-thmname fq468-projection-weight-owner-reset-algebra
     :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-weight-owner-next-algebra
     :svtv fq468-projection-weight-owner :svtv-spec fq468-projection-weight-owner-spec
     :input-vars () :spec-override-vars ()
     :override-vars (parent done-seen reader clear locked upstream parent-fail reader-fail meta-fail
                     engine-fail engine-busy engine-done engine-seen start descriptor activation last
                     activation-error weight-error result-error retire-error group groups done-ready
                     response response-fault owner outstanding response-accept drained meta-busy
                     accepted expected-beats issued consumed expected-words pair-boundary
                     reader-descriptor beat-base word-base offered-job reader-columns meta-ready
                     meta-take meta-done meta-count lanes reader-group meta-row meta-last multiplier
                     header-take weight-accept weight-last)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1))
     :unsigned-byte-hyps t :output-vars (next-parent next-reader next-done-seen)
     :hyp (fq468-projection-weight-ownership parent reader done-seen)
     :concl (fq468-projection-weight-ownership next-parent next-reader next-done-seen)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-clock-preserves-weight-ownership
     :svtv-spec-thmname fq468-projection-weight-owner-next-algebra
     :eliminate-override-vars :all :rule-classes nil)))
