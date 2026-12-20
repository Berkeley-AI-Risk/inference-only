(in-package "SV")

(include-book "embedding-memory-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-tied-metadata-reader-view ()
  (let ((path "u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.u_metadata_reader."))
    `(defsvtv$ fq468-tied-metadata-reader :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low
         :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string path "reset_n") reset :cond reset-test :output reset-seen)
          (,(concatenate 'string path "state_q") phase :cond phase-test :output phase-seen)
          (,(concatenate 'string path "start_valid_i") start :cond start-test :output start-seen)
          (,(concatenate 'string path "model_locked_i") lock :cond lock-test :output lock-seen)
          (,(concatenate 'string path "clear_i") clear :cond clear-test :output clear-seen)
          (,(concatenate 'string path "upstream_fail_closed_i") upstream :cond upstream-test :output upstream-seen)
          (,(concatenate 'string path "fail_closed_q") fail :cond fail-test :output fail-seen)
          (,(concatenate 'string path "fixed_group_i") requested-group :cond requested-group-test :output requested-group-seen)
          (,(concatenate 'string path "fixed_layer_i") requested-layer :cond requested-layer-test :output requested-layer-seen)
          (,(concatenate 'string path "fixed_job_i") requested-job :cond requested-job-test :output requested-job-seen)
          (,(concatenate 'string path "group_base_word_q") base :cond base-test :output base-seen)
          (,(concatenate 'string path "group_q") group :cond group-test :output group-seen)
          (,(concatenate 'string path "valid_lanes_q") lanes :cond lanes-test :output lanes-seen)
          (,(concatenate 'string path "word_in_group_q") word-index :cond word-index-test :output word-index-seen)
          (,(concatenate 'string path "record_in_word_q") record-index :cond record-index-test :output record-index-seen)
          (,(concatenate 'string path "request_outstanding_q") outstanding :cond outstanding-test :output outstanding-seen)
          (,(concatenate 'string path "response_word_q") saved :cond saved-test :output saved-seen)
          (,(concatenate 'string path "private_word_req_ready_i") ready :cond ready-test :output ready-seen)
          (,(concatenate 'string path "private_word_rsp_valid_i") response :cond response-test :output response-seen)
          (,(concatenate 'string path "private_word_rsp_fault_i") error :cond error-test :output error-seen)
          (,(concatenate 'string path "private_word_rsp_data_i") word :cond word-test :output word-seen)
          (,(concatenate 'string path "response_transfer") take-word :cond take-word-test :output take-word-seen))
         :outputs
         ((,(concatenate 'string path "private_word_req_valid_o") request)
          (,(concatenate 'string path "private_word_req_index_o") address)
          (,(concatenate 'string path "request_transfer") request-take)
          (,(concatenate 'string path "private_word_rsp_ready_o") response-ready)
          (,(concatenate 'string path "metadata_valid_o") valid)
          (,(concatenate 'string path "metadata_exponent_o") exponent)
          (,(concatenate 'string path "metadata_multiplier_o") multiplier)
          (,(concatenate 'string path "metadata_row_index_o") row)
          (,(concatenate 'string path "metadata_last_o") last)))
        (:label rise
         :inputs (("core_clk_i" 1))
         :overrides
         ((,(concatenate 'string path "reset_n") rise-reset :cond rise-reset-test :output rise-reset-seen)
          (,(concatenate 'string path "state_q") rise-phase :cond rise-phase-test :output rise-phase-seen)
          (,(concatenate 'string path "clear_i") rise-clear :cond rise-clear-test :output rise-clear-seen)
          (,(concatenate 'string path "request_transfer") rise-request-take :cond rise-request-test :output rise-request-take-seen)
          (,(concatenate 'string path "response_transfer") rise-take :cond rise-take-test :output rise-take-seen)
          (,(concatenate 'string path "private_word_rsp_data_i") rise-word :cond rise-word-test :output rise-word-seen)))
        (:label after
         :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string path "reset_n") after-reset :cond after-reset-test :output after-reset-seen))
         :outputs
         ((,(concatenate 'string path "state_q") next-phase)
          (,(concatenate 'string path "response_word_q") next-word)
          (,(concatenate 'string path "group_base_word_q") next-base)
          (,(concatenate 'string path "group_q") next-group)
          (,(concatenate 'string path "valid_lanes_q") next-lanes)
          (,(concatenate 'string path "word_in_group_q") next-word-index)
          (,(concatenate 'string path "record_in_word_q") next-record-index)
          (,(concatenate 'string path "request_outstanding_q") next-outstanding)))))))

(fq468-define-tied-metadata-reader-view)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-tied-metadata-reader-data)
 (make-event
  '(def-svtv-refinement fq468-tied-metadata-reader fq468-tied-metadata-reader-data
    :svtv-spec fq468-tied-metadata-reader-spec :inclusive-overridekeys t
    :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-tied-metadata-reader-descriptor-algebra
    :svtv fq468-tied-metadata-reader :svtv-spec fq468-tied-metadata-reader-spec
    :input-vars () :spec-override-vars () :override-vars (requested-group)
    :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1) (phase 0) (start 1)
                            (lock 1) (clear 0) (rise-clear 0) (upstream 0) (fail 0)
                            (requested-layer 7) (requested-job 7) (response 0))
    :unsigned-byte-hyps t :output-vars (next-phase next-base next-group next-lanes next-word-index next-record-index)
    :hyp (< requested-group 63)
    :concl (and (equal next-phase 1) (equal next-base (+ 213744 (* 8 requested-group)))
                (equal next-group requested-group) (equal next-lanes (if (equal requested-group 62) 51 64))
                (equal next-word-index 0) (equal next-record-index 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-tied-metadata-descriptor-starts-at-its-eight-word-region
    :svtv-spec-thmname fq468-tied-metadata-reader-descriptor-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-tied-metadata-request-port-algebra
    :svtv fq468-tied-metadata-reader :svtv-spec fq468-tied-metadata-reader-spec
    :input-vars () :spec-override-vars () :override-vars (base word-index ready)
    :override-var-bindings ((phase 1) (lock 1) (clear 0) (upstream 0) (fail 0))
    :unsigned-byte-hyps t :output-vars (request address request-take)
    :hyp (< (+ base word-index) 524288)
    :concl (and (equal request 1) (equal address (+ base word-index)) (equal request-take ready))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-tied-metadata-request-addresses-the-registered-word-index
    :svtv-spec-thmname fq468-tied-metadata-request-port-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-tied-metadata-request-capture-algebra
    :svtv fq468-tied-metadata-reader :svtv-spec fq468-tied-metadata-reader-spec
    :input-vars () :spec-override-vars () :override-vars (base word-index)
    :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1) (phase 1) (start 0)
                            (lock 1) (clear 0) (rise-clear 0) (upstream 0) (fail 0)
                            (response 0) (error 0) (ready 1) (rise-request-take 1))
    :unsigned-byte-hyps t :output-vars (next-phase next-base next-word-index next-outstanding)
    :concl (and (equal next-phase 2) (equal next-outstanding 1)
                (equal next-base base) (equal next-word-index word-index))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-tied-metadata-request-records-one-outstanding-word
    :svtv-spec-thmname fq468-tied-metadata-request-capture-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-tied-metadata-response-capture-algebra
    :svtv fq468-tied-metadata-reader :svtv-spec fq468-tied-metadata-reader-spec
    :input-vars () :spec-override-vars () :override-vars (word base word-index)
    :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1) (phase 2) (start 0)
                            (lock 1) (clear 0) (rise-clear 0) (upstream 0) (fail 0) (outstanding 1)
                            (response 1) (error 0) (take-word 1) (rise-take 1) (rise-word word))
    :unsigned-byte-hyps t :output-vars (next-phase next-word next-base next-word-index next-record-index next-outstanding)
    :concl (and (equal next-phase 3) (equal next-word word) (equal next-base base)
                (equal next-word-index word-index) (equal next-record-index 0) (equal next-outstanding 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-accepted-tied-metadata-response-latches-the-physical-word
    :svtv-spec-thmname fq468-tied-metadata-response-capture-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-tied-metadata-emission-holds-word-algebra
    :svtv fq468-tied-metadata-reader :svtv-spec fq468-tied-metadata-reader-spec
    :input-vars () :spec-override-vars () :override-vars (saved)
    :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1) (phase 3) (rise-phase 3)
                            (clear 0) (rise-clear 0))
    :unsigned-byte-hyps t :output-vars (next-word)
    :concl (equal next-word saved)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-tied-metadata-emission-holds-the-captured-response-word
    :svtv-spec-thmname fq468-tied-metadata-emission-holds-word-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-tied-metadata-record-output-algebra
    :svtv fq468-tied-metadata-reader :svtv-spec fq468-tied-metadata-reader-spec
    :input-vars () :spec-override-vars () :override-vars (word-index record-index lanes group saved)
    :override-var-bindings ((phase 3) (lock 1) (clear 0) (upstream 0) (fail 0))
    :unsigned-byte-hyps t :output-vars (valid exponent multiplier row last)
    :concl
    (let* ((lane (+ (* 8 word-index) record-index))
           (record (loghead 32 (logtail (* 32 record-index) saved)))
           (scale (loghead 16 (logtail 8 record)))
           (emit (and (< lane lanes) (< record (expt 2 24)) (< 0 scale) (< scale 32768))))
      (and (equal valid (if emit 1 0))
           (equal exponent (if emit (loghead 8 record) 0))
           (equal multiplier (if emit scale 0))
           (equal row (if emit (+ (* 64 group) lane) 0))
           (equal last (if (and emit (equal (+ 1 lane) lanes)) 1 0))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-tied-metadata-reader-emits-the-indexed-record-for-its-real-lane
    :svtv-spec-thmname fq468-tied-metadata-record-output-algebra
    :eliminate-override-vars :all :rule-classes nil)))
