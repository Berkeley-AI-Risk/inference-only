(in-package "SV")

(include-book "embedding-width-buffer-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-raw-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-embedding-weight-route-view ()
  (let ((path "u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader."))
    `(defsvtv$ fq468-embedding-weight-route :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label sample
         :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string path "state_q") phase :cond phase-test :output phase-seen)
          (,(concatenate 'string path "owner_q") owner :cond owner-test :output owner-seen)
          (,(concatenate 'string path "fail_closed_q") fail :cond fail-test :output fail-seen)
          (,(concatenate 'string path "meta_fail") meta-fail :cond meta-fail-test :output meta-fail-seen)
          (,(concatenate 'string path "upstream_fail_closed_i") upstream :cond upstream-test :output upstream-seen)
          (,(concatenate 'string path "clear_i") clear :cond clear-test :output clear-seen)
          (,(concatenate 'string path "private_word_rsp_valid_i") response :cond response-test :output response-seen)
          (,(concatenate 'string path "private_word_rsp_fault_i") error :cond error-test :output error-seen)
          (,(concatenate 'string path "adapter_word_ready") adapter-ready :cond adapter-ready-test :output adapter-ready-seen)
          (,(concatenate 'string path "adapter_weight_valid") adapter-valid :cond adapter-valid-test :output adapter-valid-seen)
          (,(concatenate 'string path "beat_buffer_ready") buffer-ready :cond buffer-ready-test :output buffer-ready-seen)
          (,(concatenate 'string path "beat_buffer_valid") buffer-valid :cond buffer-valid-test :output buffer-valid-seen)
          (,(concatenate 'string path "beat_buffer_data") buffered :cond buffered-test :output buffered-seen)
          (,(concatenate 'string path "weight_ready_i") group-ready :cond group-ready-test :output group-ready-seen))
         :outputs
         ((,(concatenate 'string path "private_word_rsp_ready_o") response-ready)
          (,(concatenate 'string path "weight_response_accept") response-take)
          (,(concatenate 'string path "u_width_adapter.input_transfer") adapter-take)
          (,(concatenate 'string path "u_width_adapter.weight_ready") adapter-beat-ready)
          (,(concatenate 'string path "u_weight_beat_register.push") buffer-push)
          (,(concatenate 'string path "u_weight_beat_register.pop") buffer-pop)
          (,(concatenate 'string path "weight_valid_o") group-valid)
          (,(concatenate 'string path "weight_data_o") group-word)
          (,(concatenate 'string path "weight_accept") group-take)))))))

(fq468-define-embedding-weight-route-view)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-embedding-weight-route-data)
 (make-event
  '(def-svtv-refinement fq468-embedding-weight-route fq468-embedding-weight-route-data
    :svtv-spec fq468-embedding-weight-route-spec :inclusive-overridekeys t
    :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-embedding-weight-route-algebra
    :svtv fq468-embedding-weight-route :svtv-spec fq468-embedding-weight-route-spec
    :input-vars () :spec-override-vars ()
    :override-vars (response adapter-ready adapter-valid buffer-ready buffer-valid buffered group-ready)
    :override-var-bindings ((phase 4) (owner 2) (fail 0) (meta-fail 0) (upstream 0) (clear 0) (error 0))
    :unsigned-byte-hyps t
    :output-vars (response-ready response-take adapter-take adapter-beat-ready buffer-push buffer-pop group-valid group-word group-take)
    :concl
    (let ((take-response (if (and (equal response 1) (equal adapter-ready 1)) 1 0))
          (take-beat (if (and (equal buffer-valid 1) (equal group-ready 1)) 1 0)))
      (and (equal response-ready adapter-ready)
           (equal response-take take-response) (equal adapter-take take-response)
           (equal adapter-beat-ready buffer-ready)
           (equal buffer-push (if (and (equal adapter-valid 1) (equal buffer-ready 1)) 1 0))
           (equal buffer-pop take-beat) (equal group-take take-beat)
           (equal group-valid buffer-valid)
           (equal group-word (if (equal buffer-valid 1) buffered 0))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-embedding-weight-returns-enter-the-adapter-and-registered-beats-reach-the-reader
    :svtv-spec-thmname fq468-embedding-weight-route-algebra
    :eliminate-override-vars :all :rule-classes nil)))

(defthm fq468-g50-embedding-weight-payload-probes-share-the-physical-data-path
  (let ((memory (fq468-embedding-memory-edge-fsm-output-map))
        (adapter (fq468-embedding-width-adapter-fsm-output-map))
        (buffer (fq468-embedding-beat-buffer-fsm-output-map))
        (route (fq468-embedding-weight-route-fsm-output-map))
        (consumer (fq468-embedding-raw-edge-fsm-output-map)))
    (and (equal (cadr (hons-get 'reader-data memory)) (cadr (hons-get 'word-seen adapter)))
         (equal (cadr (hons-get 'beat adapter)) (cadr (hons-get 'word-seen buffer)))
         (equal (cadr (hons-get 'output-word buffer)) (cadr (hons-get 'buffered-seen route)))
         (equal (cadr (hons-get 'group-word route)) (cadr (hons-get 'beat-seen consumer)))
         (equal (cadr (hons-get 'group-valid route)) (cadr (hons-get 'valid-seen consumer)))))
  :hints (("Goal"
           :in-theory (enable fq468-embedding-memory-edge-fsm-output-map
                              fq468-embedding-width-adapter-fsm-output-map fq468-embedding-beat-buffer-fsm-output-map
                              fq468-embedding-weight-route-fsm-output-map fq468-embedding-raw-edge-fsm-output-map)))
  :rule-classes nil)
