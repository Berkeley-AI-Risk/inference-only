(in-package "SV")

(include-book "projection-metadata-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-stripe-route-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-projection-metadata-reader-view ()
  (let ((path (concatenate 'string "u_machine.u_machine.u_six_layers.u_datapath.u_projection."
                          "u_group_stream.u_metadata_reader.")))
    `(defsvtv$ fq468-projection-metadata-reader-edge :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string path "reset_n") reset :cond reset-c :output reset-seen)
          (,(concatenate 'string path "state_q") phase :cond phase-c :output reader-state)
          (,(concatenate 'string path "word_in_group_q") word-index :cond word-index-c :output metadata-word-index)
          (,(concatenate 'string path "record_in_word_q") slot :cond slot-c :output metadata-slot)
          (,(concatenate 'string path "response_word_q") saved :cond saved-c :output metadata-saved-word)
          (,(concatenate 'string path "group_q") group :cond group-c :output reader-group)
          (,(concatenate 'string path "valid_lanes_q") lanes :cond lanes-c :output reader-lanes)
          (,(concatenate 'string path "request_transfer") request :cond request-c :output metadata-request-take)
          (,(concatenate 'string path "response_transfer") response :cond response-c :output metadata-response-take)
          (,(concatenate 'string path "metadata_transfer") emit :cond emit-c :output metadata-take)
          (,(concatenate 'string path "private_word_rsp_data_i") incoming :cond data-c :output response-data)
          (,(concatenate 'string path "private_word_rsp_valid_i") reply-valid :cond rv-c :output response-valid)
          (,(concatenate 'string path "private_word_rsp_fault_i") reply-fault :cond rf-c :output response-fault)
          (,(concatenate 'string path "request_outstanding_q") pending :cond pending-c :output response-pending)
          (,(concatenate 'string path "start_valid_i") start :cond start-c :output start-seen)
          (,(concatenate 'string path "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string path "model_locked_i") lock :cond lock-c :output lock-seen)
          (,(concatenate 'string path "upstream_fail_closed_i") upstream :cond up-c :output upstream-seen)
          (,(concatenate 'string path "fail_closed_q") fail :cond fail-c :output fail-seen))
         :outputs
         ((,(concatenate 'string path "private_word_rsp_ready_o") response-ready)
          (,(concatenate 'string path "current_lane") current-lane)
          (,(concatenate 'string path "current_record") current-record)
          (,(concatenate 'string path "metadata_valid_o") metadata-valid)
          (,(concatenate 'string path "metadata_exponent_o") metadata-exponent)
          (,(concatenate 'string path "metadata_multiplier_o") metadata-multiplier)
          (,(concatenate 'string path "metadata_row_index_o") metadata-row)
          (,(concatenate 'string path "metadata_last_o") metadata-last)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides
         ((,(concatenate 'string path "reset_n") rise-reset :cond rr-c :output rise-reset-seen)
          (,(concatenate 'string path "private_word_rsp_data_i") rise-word :cond rw-c :output rise-word-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,(concatenate 'string path "reset_n") after-reset :cond ar-c :output after-reset-seen))
         :outputs
         ((,(concatenate 'string path "state_q") next-state)
          (,(concatenate 'string path "word_in_group_q") next-word-index)
          (,(concatenate 'string path "record_in_word_q") next-slot)
          (,(concatenate 'string path "response_word_q") next-saved)))))))

(fq468-define-projection-metadata-reader-view)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-projection-metadata-reader-data)
 (make-event
  '(def-svtv-refinement fq468-projection-metadata-reader-edge fq468-projection-metadata-reader-data
    :svtv-spec fq468-projection-metadata-reader-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-metadata-lane-algebra
    :svtv fq468-projection-metadata-reader-edge :svtv-spec fq468-projection-metadata-reader-spec
    :input-vars () :spec-override-vars () :override-vars (word-index slot saved group lanes)
    :override-var-bindings ((phase 3) (clear 0) (lock 1) (fail 0) (upstream 0))
    :unsigned-byte-hyps t :output-vars (current-lane current-record metadata-valid metadata-exponent
                                        metadata-multiplier metadata-row metadata-last)
    :enable (fq468-projection-metadata-record)
    :concl (let* ((lane (+ (* 8 word-index) slot)) (record (fq468-projection-metadata-record saved slot))
                  (scale (loghead 16 (logtail 8 record)))
                  (valid (and (< lane lanes) (unsigned-byte-p 24 record) (< 0 scale) (< scale 32768))))
             (and (equal current-lane lane) (equal current-record record)
                  (equal metadata-valid (if valid 1 0))
                  (equal metadata-exponent (if valid (loghead 8 record) 0))
                  (equal metadata-multiplier (if valid scale 0))
                  (equal metadata-row (if valid (+ (* 64 group) lane) 0))
                  (equal metadata-last (if (and valid (equal (+ 1 lane) lanes)) 1 0))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-metadata-reader-decodes-the-selected-real-record
    :svtv-spec-thmname fq468-projection-metadata-lane-algebra :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-metadata-load-algebra
    :svtv fq468-projection-metadata-reader-edge :svtv-spec fq468-projection-metadata-reader-spec
    :input-vars () :spec-override-vars () :override-vars (incoming word-index)
    :override-var-bindings ((phase 2) (clear 0) (lock 1) (start 0) (upstream 0)
                            (reply-valid 1) (pending 1) (reply-fault 0)
                            (reset 1) (rise-reset 1) (after-reset 1) (rise-word incoming))
    :unsigned-byte-hyps t :output-vars (metadata-response-take next-state next-word-index next-slot next-saved)
    :concl (and (equal metadata-response-take 1) (equal next-state 3) (equal next-word-index word-index)
                (equal next-slot 0) (equal next-saved incoming))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-metadata-reader-latches-the-owned-word-in-wait
    :svtv-spec-thmname fq468-projection-metadata-load-algebra :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-metadata-scan-algebra
    :svtv fq468-projection-metadata-reader-edge :svtv-spec fq468-projection-metadata-reader-spec
    :input-vars () :spec-override-vars () :override-vars (word-index slot saved lanes emit)
    :override-var-bindings ((phase 3) (clear 0) (lock 1) (start 0) (upstream 0)
                            (reply-valid 0) (reply-fault 0) (reset 1) (rise-reset 1) (after-reset 1))
    :unsigned-byte-hyps t :output-vars (next-state next-word-index next-slot next-saved)
    :enable (fq468-projection-metadata-record)
    :hyp (let* ((lane (+ (* 8 word-index) slot)) (record (fq468-projection-metadata-record saved slot))
                (scale (loghead 16 (logtail 8 record))))
           (if (< lane lanes)
               (and (unsigned-byte-p 24 record) (< 0 scale) (< scale 32768))
             (and (equal record 0) (equal emit 0))))
    :concl (let* ((advance (or (equal emit 1) (<= lanes (+ (* 8 word-index) slot))))
                  (word-done (and advance (equal slot 7))))
             (and (equal next-state (if word-done (if (equal word-index 7) 4 1) 3))
                  (equal next-word-index (if (and word-done (< word-index 7)) (+ 1 word-index) word-index))
                  (equal next-slot (if word-done 0 (if advance (+ 1 slot) slot)))
                  (equal next-saved saved)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-metadata-reader-advances-only-on-real-acceptance-or-zero-padding
    :svtv-spec-thmname fq468-projection-metadata-scan-algebra :eliminate-override-vars :all :rule-classes nil)))

(defthm fq468-g50-projection-metadata-source-pins-match-the-owned-model-reply
  (let ((reader (fq468-projection-metadata-reader-edge-fsm-output-map))
        (route (fq468-projection-stripe-route-edge-fsm-output-map)))
    (and (equal (cadr (hons-get 'response-valid reader)) (cadr (hons-get 'metadata-reply route)))
         (equal (cadr (hons-get 'response-ready reader)) (cadr (hons-get 'meta-ready-seen route)))
         (equal (cadr (hons-get 'response-data reader)) (cadr (hons-get 'response-word route)))))
  :hints (("Goal" :in-theory (enable fq468-projection-metadata-reader-edge-fsm-output-map
                                    fq468-projection-stripe-route-edge-fsm-output-map)))
  :rule-classes nil)
