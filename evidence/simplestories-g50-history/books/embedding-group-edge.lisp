(in-package "SV")

(include-book "step-replay-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

; The embedding and final head share the job-7 tied matrix. The embedding
; requests a whole group and selects its own lane from each returned beat.
(defsvtv$ fq468-embedding-group-edge :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low
   :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_machine.u_token_shell.u_fixed_embedding.token_q"
     token :cond token-test :output token-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.fixed_group_i"
     group :cond group-test :output group-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.start_valid_i"
     valid :cond valid-test :output valid-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.start_ready_o"
     ready :cond ready-test :output ready-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.state_q"
     phase :cond phase-test :output phase-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.owner_q"
     owner :cond owner-test :output owner-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.reset_n"
     reset :cond reset-test :output reset-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.clear_i"
     clear :cond clear-test :output clear-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.model_locked_i"
     lock :cond lock-test :output lock-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.fail_closed_q"
     fail :cond fail-test :output fail-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.meta_fail"
     meta-fail :cond meta-fail-test :output meta-fail-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.upstream_fail_closed_i"
     upstream :cond upstream-test :output upstream-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.private_word_rsp_valid_i"
     rsp :cond rsp-test :output rsp-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.issued_words_q"
     issued :cond issued-test :output issued-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.group_words_q"
     words :cond words-test :output words-seen)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.weight_base_word_q"
     weight-base :cond weight-base-test :output weight-base-seen))
   :outputs
   (("u_machine.u_machine.u_token_shell.u_fixed_embedding.token_lane" lane)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.fixed_layer_i" layer)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.fixed_job_i" job)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.private_word_req_valid_o" req-valid)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.private_word_req_index_o" req-address)))
  (:label rising
   :inputs (("core_clk_i" 1))
   :overrides
   (("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.reset_n"
     rise-reset :cond rise-reset-test :output rise-reset-seen)))
  (:label after
   :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.reset_n"
     after-reset :cond after-reset-test :output after-reset-seen))
   :outputs
   (("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.state_q" next-phase)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.owner_q" next-owner)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.group_q" next-group)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.layer_q" next-layer)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.job_q" next-job)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.valid_lanes_q" next-valid-lanes)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.group_words_q" next-words)
    ("u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.weight_base_word_q" next-base)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-embedding-group-data)
 (make-event '(def-svtv-refinement fq468-embedding-group-edge fq468-embedding-group-data
              :svtv-spec fq468-embedding-group-spec :inclusive-overridekeys t
              :fsm g50-candidate-board-fsm))

 (make-event
  '(def-svtv-generalized-thm fq468-embedding-group-split-algebra
    :svtv fq468-embedding-group-edge :svtv-spec fq468-embedding-group-spec
    :input-vars () :spec-override-vars () :override-vars (token)
    :unsigned-byte-hyps t :output-vars (group-seen lane layer job)
    :concl (and (equal group-seen (logtail 6 token))
                (equal lane (loghead 6 token))
                (equal layer 7) (equal job 7))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-embedding-token-selects-tied-group-and-lane
    :svtv-spec-thmname fq468-embedding-group-split-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-tied-group-admission-algebra
    :svtv fq468-embedding-group-edge :svtv-spec fq468-embedding-group-spec
    :input-vars () :spec-override-vars () :override-vars (group)
    :override-var-bindings ((valid 1) (ready 1) (phase 0) (owner 0)
                            (reset 1) (rise-reset 1) (after-reset 1)
                            (clear 0) (lock 1) (fail 0) (meta-fail 0) (upstream 0) (rsp 0))
    :unsigned-byte-hyps t
    :output-vars (next-phase next-owner next-group next-layer next-job
                  next-valid-lanes next-words next-base)
    :hyp (< group 63)
    :concl (and (equal next-phase 1) (equal next-owner 1)
                (equal next-group group) (equal next-layer 7) (equal next-job 7)
                (equal next-valid-lanes (if (equal group 62) 51 64))
                (equal next-words 640)
                (equal next-base (+ 171480 (* 640 group))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-accepted-embedding-group-installs-the-tied-descriptor
    :svtv-spec-thmname fq468-tied-group-admission-algebra
    :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-tied-weight-request-algebra
    :svtv fq468-embedding-group-edge :svtv-spec fq468-embedding-group-spec
    :input-vars () :spec-override-vars () :override-vars (weight-base issued)
    :override-var-bindings ((phase 4) (owner 2) (words 640) (fail 0) (meta-fail 0)
                            (upstream 0) (clear 0))
    :unsigned-byte-hyps t :output-vars (req-valid req-address)
    :hyp (and (< issued 640) (< (+ weight-base issued) 211800))
    :concl (and (equal req-valid 1)
                (equal req-address (+ weight-base issued)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-embedding-weight-offer-addresses-the-next-tied-word
    :svtv-spec-thmname fq468-tied-weight-request-algebra
    :eliminate-override-vars :all :rule-classes nil)))
