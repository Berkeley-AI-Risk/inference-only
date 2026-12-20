(in-package "SV")

(include-book "projection-model-owner-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-projection-stripe-route-view ()
  (let ((job "u_machine.u_machine.u_six_layers.u_datapath.u_projection.")
        (stream "u_machine.u_machine.u_six_layers.u_datapath.u_projection.u_group_stream."))
    `(defsvtv$ fq468-projection-stripe-route-edge :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string stream "state_q") phase :cond phase-c :output state-seen)
          (,(concatenate 'string stream "owner_q") owner :cond owner-c :output owner-seen)
          (,(concatenate 'string stream "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string stream "fail_closed_q") fail :cond fail-c :output fail-seen)
          (,(concatenate 'string stream "meta_fail") meta-fail :cond mf-c :output meta-fail-seen)
          (,(concatenate 'string stream "upstream_fail_closed_i") upstream :cond up-c :output upstream-seen)
          (,(concatenate 'string stream "private_word_rsp_valid_i") reply :cond reply-c :output reply-seen)
          (,(concatenate 'string stream "private_word_rsp_fault_i") reply-fault :cond rf-c :output reply-fault-seen)
          (,(concatenate 'string stream "adapter_word_ready") adapter-ready :cond ar-c :output adapter-ready-seen)
          (,(concatenate 'string stream "meta_rsp_ready") meta-ready :cond mr-c :output meta-ready-seen)
          (,(concatenate 'string stream "beat_buffer_valid") buffered :cond bv-c :output buffered-seen)
          (,(concatenate 'string stream "beat_buffer_ready") buffer-ready :cond br-c :output buffer-ready-seen)
          (,(concatenate 'string stream "beat_buffer_data") buffered-word :cond bw-c :output buffered-word-seen)
          (,(concatenate 'string stream "adapter_weight_valid") adapter-valid :cond av-c :output adapter-valid-seen)
          (,(concatenate 'string stream "weight_ready_i") consumer-ready :cond cr-c :output consumer-ready-seen)
          (,(concatenate 'string stream "issued_words_q") issued :cond issued-c :output issued-seen)
          (,(concatenate 'string stream "group_words_q") count :cond count-c :output count-seen)
          (,(concatenate 'string stream "weight_base_word_q") base :cond base-c :output base-seen))
         :outputs
         ((,(concatenate 'string stream "private_word_req_valid_o") request-valid)
          (,(concatenate 'string stream "private_word_req_index_o") request-address)
          (,(concatenate 'string stream "private_word_rsp_ready_o") response-ready)
          (,(concatenate 'string stream "private_word_rsp_data_i") response-word)
          (,(concatenate 'string stream "meta_rsp_valid") metadata-reply)
          (,(concatenate 'string stream "weight_response_accept") weight-reply)
          (,(concatenate 'string stream "u_width_adapter.input_transfer") width-take)
          (,(concatenate 'string stream "u_width_adapter.ddr_word_data") width-word)
          (,(concatenate 'string stream "u_width_adapter.weight_ready") width-output-ready)
          (,(concatenate 'string stream "u_weight_beat_register.push") stripe-push)
          (,(concatenate 'string stream "u_weight_beat_register.pop") stripe-pop)
          (,(concatenate 'string stream "weight_accept") stream-take)
          (,(concatenate 'string job "weight_transfer") weight-take)
          (,(concatenate 'string job "stream_weight_data") weight-word-seen)))))))

(fq468-define-projection-stripe-route-view)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-projection-stripe-route-data)
 (make-event
  '(def-svtv-refinement fq468-projection-stripe-route-edge fq468-projection-stripe-route-data
    :svtv-spec fq468-projection-stripe-route-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-live-weight-reply-algebra
    :svtv fq468-projection-stripe-route-edge :svtv-spec fq468-projection-stripe-route-spec
    :input-vars () :spec-override-vars () :override-vars (reply adapter-ready)
    :override-var-bindings ((phase 4) (owner 2) (clear 0) (fail 0) (meta-fail 0) (upstream 0) (reply-fault 0))
    :unsigned-byte-hyps t :output-vars (response-ready metadata-reply weight-reply width-take)
    :concl (let ((take (if (and (equal reply 1) (equal adapter-ready 1)) 1 0)))
             (and (equal response-ready adapter-ready) (equal metadata-reply 0)
                  (equal weight-reply take) (equal width-take take)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-weight-reply-is-the-adapter-input-transfer
    :svtv-spec-thmname fq468-projection-live-weight-reply-algebra :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-metadata-reply-algebra
    :svtv fq468-projection-stripe-route-edge :svtv-spec fq468-projection-stripe-route-spec
    :input-vars () :spec-override-vars () :override-vars (reply meta-ready)
    :override-var-bindings ((owner 1))
    :unsigned-byte-hyps t :output-vars (response-ready metadata-reply weight-reply width-take)
    :concl (and (equal response-ready meta-ready) (equal metadata-reply reply)
                (equal weight-reply 0) (equal width-take 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-metadata-reply-cannot-enter-the-weight-adapter
    :svtv-spec-thmname fq468-projection-metadata-reply-algebra :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-drain-reply-algebra
    :svtv fq468-projection-stripe-route-edge :svtv-spec fq468-projection-stripe-route-spec
    :input-vars () :spec-override-vars () :override-vars (phase clear reply)
    :override-var-bindings ((owner 2))
    :unsigned-byte-hyps t :output-vars (response-ready metadata-reply weight-reply width-take stripe-push stripe-pop weight-take)
    :hyp (or (equal clear 1) (equal phase 6) (equal phase 7))
    :concl (and (equal response-ready 1) (equal metadata-reply 0) (equal weight-reply reply)
                (equal width-take 0) (equal stripe-push 0) (equal stripe-pop 0) (equal weight-take 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-drains-canceled-words-without-tile-admission
    :svtv-spec-thmname fq468-projection-drain-reply-algebra :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-weight-request-algebra
    :svtv fq468-projection-stripe-route-edge :svtv-spec fq468-projection-stripe-route-spec
    :input-vars () :spec-override-vars () :override-vars (issued count base)
    :override-var-bindings ((phase 4) (owner 2) (clear 0) (fail 0) (meta-fail 0) (upstream 0))
    :unsigned-byte-hyps t :output-vars (request-valid request-address)
    :hyp (and (< issued count) (< (+ base issued) (expt 2 19)))
    :concl (and (equal request-valid 1) (equal request-address (+ base issued)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-weight-request-selects-the-next-group-word
    :svtv-spec-thmname fq468-projection-weight-request-algebra :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-live-stripe-algebra
    :svtv fq468-projection-stripe-route-edge :svtv-spec fq468-projection-stripe-route-spec
    :input-vars () :spec-override-vars ()
    :override-vars (buffered buffer-ready consumer-ready adapter-valid)
    :override-var-bindings ((phase 4) (clear 0) (fail 0) (meta-fail 0) (upstream 0))
    :unsigned-byte-hyps t
    :output-vars (stripe-push stripe-pop width-output-ready stream-take weight-take)
    :concl (let ((take (if (and (equal buffered 1) (equal consumer-ready 1)) 1 0)))
             (and (equal width-output-ready buffer-ready)
                  (equal stripe-push (if (and (equal buffer-ready 1) (equal adapter-valid 1)) 1 0))
                  (equal stripe-pop take) (equal stream-take take) (equal weight-take take)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-beat-buffer-transfers-use-the-live-handshakes
    :svtv-spec-thmname fq468-projection-live-stripe-algebra :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-live-stripe-data-algebra
    :svtv fq468-projection-stripe-route-edge :svtv-spec fq468-projection-stripe-route-spec
    :input-vars () :spec-override-vars () :override-vars (buffered-word)
    :override-var-bindings ((phase 4) (clear 0) (fail 0) (meta-fail 0) (upstream 0) (buffered 1))
    :unsigned-byte-hyps t :output-vars (weight-word-seen)
    :concl (equal weight-word-seen buffered-word)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-live-stripe-data-is-the-registered-word
    :svtv-spec-thmname fq468-projection-live-stripe-data-algebra :eliminate-override-vars :all :rule-classes nil)))

(defthm fq468-g50-projection-width-input-aliases-the-word-service
  (let ((route (fq468-projection-stripe-route-edge-fsm-output-map))
        (owner (fq468-datapath-ddr-edge-fsm-output-map)))
    (and (equal (cadr (hons-get 'response-word route)) (cadr (hons-get 'width-word route)))
         (equal (cadr (hons-get 'response-word route)) (cadr (hons-get 'projection-response-word owner)))
         (equal (cadr (hons-get 'reply-seen route)) (cadr (hons-get 'projection-response-valid owner)))
         (equal (cadr (hons-get 'response-ready route)) (cadr (hons-get 'projection-response-ready owner)))))
  :hints (("Goal" :in-theory (enable fq468-projection-stripe-route-edge-fsm-output-map
                                    fq468-datapath-ddr-edge-fsm-output-map)))
  :rule-classes nil)
