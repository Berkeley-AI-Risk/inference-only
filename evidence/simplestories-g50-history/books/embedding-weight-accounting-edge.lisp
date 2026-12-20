(in-package "SV")

(include-book "embedding-group-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-ddr-fill-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-weight-accounting-view ()
  (let ((path "u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader."))
    `(defsvtv$ fq468-weight-accounting :design *g50-board-design*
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
          (,(concatenate 'string path "private_word_req_ready_i") ready :cond ready-test :output ready-seen)
          (,(concatenate 'string path "private_word_rsp_valid_i") response :cond response-test :output response-seen)
          (,(concatenate 'string path "private_word_rsp_fault_i") error :cond error-test :output error-seen)
          (,(concatenate 'string path "header_transfer") header-take :cond header-take-test :output header-take-seen)
          (,(concatenate 'string path "weight_request_accept") issue :cond issue-test :output issue-seen)
          (,(concatenate 'string path "weight_response_accept") receive :cond receive-test :output receive-seen)
          (,(concatenate 'string path "weight_accept") retire :cond retire-test :output retire-seen)
          (,(concatenate 'string path "weight_last_o") last :cond last-test :output last-seen)
          (,(concatenate 'string path "weight_base_word_q") base :cond base-test :output base-seen)
          (,(concatenate 'string path "group_words_q") words :cond words-test :output words-seen)
          (,(concatenate 'string path "group_beats_q") beats :cond beats-test :output beats-seen)
          (,(concatenate 'string path "issued_words_q") issued :cond issued-test :output issued-seen)
          (,(concatenate 'string path "consumed_words_q") consumed :cond consumed-test :output consumed-seen)
          (,(concatenate 'string path "outstanding_words_q") pending :cond pending-test :output pending-seen)
          (,(concatenate 'string path "accepted_beats_q") accepted :cond accepted-test :output accepted-seen))
         :outputs ((,(concatenate 'string path "private_word_req_index_o") address)))
        (:label rise
         :inputs (("core_clk_i" 1))
         :overrides
         ((,(concatenate 'string path "reset_n") rise-reset :cond rise-reset-test :output rise-reset-seen)
          (,(concatenate 'string path "clear_i") rise-clear :cond rise-clear-test :output rise-clear-seen)
          (,(concatenate 'string path "header_transfer") rise-header-take :cond rise-header-take-test :output rise-header-take-seen)
          (,(concatenate 'string path "weight_request_accept") rise-issue :cond rise-issue-test :output rise-issue-seen)
          (,(concatenate 'string path "weight_response_accept") rise-receive :cond rise-receive-test :output rise-receive-seen)
          (,(concatenate 'string path "weight_accept") rise-retire :cond rise-retire-test :output rise-retire-seen)
          (,(concatenate 'string path "weight_last_o") rise-last :cond rise-last-test :output rise-last-seen)
          (,(concatenate 'string path "private_word_rsp_valid_i") rise-response :cond rise-response-test :output rise-response-seen)
          (,(concatenate 'string path "private_word_rsp_fault_i") rise-error :cond rise-error-test :output rise-error-seen)))
        (:label after
         :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string path "reset_n") after-reset :cond after-reset-test :output after-reset-seen))
         :outputs
         ((,(concatenate 'string path "state_q") next-phase)
          (,(concatenate 'string path "owner_q") next-owner)
          (,(concatenate 'string path "fail_closed_q") next-fail)
          (,(concatenate 'string path "weight_base_word_q") next-base)
          (,(concatenate 'string path "group_words_q") next-words)
          (,(concatenate 'string path "group_beats_q") next-beats)
          (,(concatenate 'string path "issued_words_q") next-issued)
          (,(concatenate 'string path "consumed_words_q") next-consumed)
          (,(concatenate 'string path "outstanding_words_q") next-pending)
          (,(concatenate 'string path "accepted_beats_q") next-accepted)))))))

(fq468-define-weight-accounting-view)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-weight-accounting-data)
 (make-event
  '(def-svtv-refinement fq468-weight-accounting fq468-weight-accounting-data
    :svtv-spec fq468-weight-accounting-spec :inclusive-overridekeys t
    :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-weight-header-start-algebra
    :svtv fq468-weight-accounting :svtv-spec fq468-weight-accounting-spec
    :input-vars () :spec-override-vars () :override-vars (base)
    :override-var-bindings ((phase 3) (owner 0) (words 640) (beats 256)
                            (response 0) (header-take 1)
                            (fail 0) (meta-fail 0) (upstream 0) (clear 0) (rise-clear 0)
                            (reset 1) (rise-reset 1) (after-reset 1))
    :unsigned-byte-hyps t
    :output-vars (next-phase next-owner next-base next-words next-beats
                  next-issued next-consumed next-pending next-accepted)
    :concl (and (equal next-phase 4) (equal next-owner 2)
                (equal next-base base) (equal next-words 640) (equal next-beats 256)
                (equal next-issued 0) (equal next-consumed 0)
                (equal next-pending 0) (equal next-accepted 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-accepted-weight-header-starts-the-empty-counters
    :svtv-spec-thmname fq468-weight-header-start-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-weight-request-index-algebra
    :svtv fq468-weight-accounting :svtv-spec fq468-weight-accounting-spec
    :input-vars () :spec-override-vars () :override-vars (base issued ready)
    :override-var-bindings ((phase 4) (owner 2) (words 640)
                            (fail 0) (meta-fail 0) (upstream 0) (clear 0))
    :unsigned-byte-hyps t :output-vars (issue-seen address)
    :hyp (and (<= issued 640) (< (+ base issued) 262144))
    :concl (and (equal issue-seen (if (< issued 640) ready 0))
                (implies (equal issue-seen 1) (equal address (+ base issued))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-tied-weight-request-accepts-exactly-the-next-group-address
    :svtv-spec-thmname fq468-weight-request-index-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-weight-accounting-edge-algebra
    :svtv fq468-weight-accounting :svtv-spec fq468-weight-accounting-spec
    :input-vars () :spec-override-vars ()
    :override-vars (base issued consumed pending accepted issue receive retire response)
    :override-var-bindings ((phase 4) (owner 2) (words 640) (beats 256)
                            (fail 0) (meta-fail 0) (upstream 0) (clear 0) (rise-clear 0)
                            (reset 1) (rise-reset 1) (after-reset 1)
                            (error 0))
    :unsigned-byte-hyps t
    :output-vars (next-phase next-owner next-base next-words next-beats next-fail
                  next-issued next-consumed next-pending next-accepted)
    :hyp (and (<= consumed issued) (<= (+ issued issue) 640) (equal pending (- issued consumed))
              (<= receive response) (implies (equal response 1) (< 0 pending))
              (< (+ accepted retire) 256))
    :concl (and (equal next-phase 4) (equal next-owner 2) (equal next-fail 0)
                (equal next-base base) (equal next-words 640) (equal next-beats 256)
                (equal next-issued (+ issued issue))
                (equal next-consumed (+ consumed receive))
                (equal next-pending (- (+ pending issue) receive))
                (equal next-accepted (+ accepted retire)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-live-weight-clock-counts-the-actual-transfers
    :svtv-spec-thmname fq468-weight-accounting-edge-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-weight-final-beat-algebra
    :svtv fq468-weight-accounting :svtv-spec fq468-weight-accounting-spec
    :input-vars () :spec-override-vars ()
    :override-vars (base issued consumed pending issue receive response last)
    :override-var-bindings ((phase 4) (owner 2) (words 640) (beats 256) (accepted 255)
                            (retire 1) (error 0)
                            (fail 0) (meta-fail 0) (upstream 0) (clear 0) (rise-clear 0)
                            (reset 1) (rise-reset 1) (after-reset 1))
    :unsigned-byte-hyps t
    :output-vars (next-phase next-owner next-base next-words next-beats next-fail
                  next-issued next-consumed next-pending next-accepted)
    :hyp (and (<= consumed issued) (<= (+ issued issue) 640) (equal pending (- issued consumed))
              (<= receive response) (implies (equal response 1) (< 0 pending)))
    :concl (let ((complete (and (equal issued 640) (equal consumed 640) (equal last 1))))
             (and (equal next-phase (if complete 5 7))
                  (equal next-owner (if complete 0 2))
                  (equal next-fail (if complete 0 1))
                  (equal next-base base) (equal next-words 640) (equal next-beats 256)
                  (equal next-issued (+ issued issue)) (equal next-consumed (+ consumed receive))
                  (equal next-pending (- (+ pending issue) receive))
                  (equal next-accepted (if complete 256 255))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-final-weight-beat-requires-the-complete-group
    :svtv-spec-thmname fq468-weight-final-beat-algebra
    :eliminate-override-vars :all :rule-classes nil)))

