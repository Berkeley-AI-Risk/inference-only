(in-package "SV")

(include-book "embedding-tied-metadata-reader-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-tied-metadata-route-view ()
  (let* ((group "u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.")
         (child (concatenate 'string group "u_metadata_reader.")))
    `(defsvtv$ fq468-tied-metadata-route :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label sample
         :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string group "state_q") phase :cond phase-test :output phase-seen)
          (,(concatenate 'string group "owner_q") owner :cond owner-test :output owner-seen)
          (,(concatenate 'string group "meta_req_valid") child-valid :cond child-valid-test :output child-valid-seen)
          (,(concatenate 'string group "meta_req_index") child-address :cond child-address-test :output child-address-seen)
          (,(concatenate 'string group "private_word_req_ready_i") outer-ready :cond outer-ready-test :output outer-ready-seen)
          (,(concatenate 'string group "private_word_rsp_valid_i") outer-response :cond outer-response-test :output outer-response-seen)
          (,(concatenate 'string group "meta_rsp_ready") child-ready :cond child-ready-test :output child-ready-seen))
         :outputs
         ((,(concatenate 'string group "private_word_req_valid_o") request)
          (,(concatenate 'string group "private_word_req_index_o") address)
          (,(concatenate 'string child "private_word_req_ready_i") request-ready)
          (,(concatenate 'string child "private_word_rsp_valid_i") response-valid)
          (,(concatenate 'string group "private_word_rsp_ready_o") response-ready)
          (,(concatenate 'string child "private_word_rsp_data_i") response-word)
          (,(concatenate 'string child "private_word_rsp_fault_i") response-fault)))))))

(fq468-define-tied-metadata-route-view)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-tied-metadata-route-data)
 (make-event
  '(def-svtv-refinement fq468-tied-metadata-route fq468-tied-metadata-route-data
    :svtv-spec fq468-tied-metadata-route-spec :inclusive-overridekeys t
    :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-tied-metadata-request-route-algebra
    :svtv fq468-tied-metadata-route :svtv-spec fq468-tied-metadata-route-spec
    :input-vars () :spec-override-vars () :override-vars (phase child-valid child-address outer-ready)
    :override-var-bindings ((owner 1))
    :unsigned-byte-hyps t :output-vars (request address request-ready)
    :hyp (or (equal phase 1) (equal phase 2))
    :concl (and (equal request child-valid) (equal address child-address)
                (equal request-ready outer-ready))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-metadata-owner-routes-its-child-request-and-ready
    :svtv-spec-thmname fq468-tied-metadata-request-route-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-tied-metadata-response-route-algebra
    :svtv fq468-tied-metadata-route :svtv-spec fq468-tied-metadata-route-spec
    :input-vars () :spec-override-vars () :override-vars (outer-response child-ready)
    :override-var-bindings ((owner 1))
    :unsigned-byte-hyps t :output-vars (response-valid response-ready)
    :concl (and (equal response-valid outer-response) (equal response-ready child-ready))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-metadata-owner-routes-its-child-response-and-ready
    :svtv-spec-thmname fq468-tied-metadata-response-route-algebra
    :eliminate-override-vars :all :rule-classes nil)))

(defthm fq468-g50-metadata-route-probes-share-the-child-and-shell-pins
  (let ((route (fq468-tied-metadata-route-fsm-output-map))
        (child (fq468-tied-metadata-reader-fsm-output-map))
        (shell (fq468-embedding-memory-edge-fsm-output-map)))
    (and (equal (cadr (hons-get 'child-valid-seen route)) (cadr (hons-get 'request child)))
         (equal (cadr (hons-get 'child-address-seen route)) (cadr (hons-get 'address child)))
         (equal (cadr (hons-get 'request-ready route)) (cadr (hons-get 'ready-seen child)))
         (equal (cadr (hons-get 'response-valid route)) (cadr (hons-get 'response-seen child)))
         (equal (cadr (hons-get 'child-ready-seen route)) (cadr (hons-get 'response-ready child)))
         (equal (cadr (hons-get 'response-word route)) (cadr (hons-get 'word-seen child)))
         (equal (cadr (hons-get 'response-fault route)) (cadr (hons-get 'error-seen child)))
         (equal (cadr (hons-get 'request route)) (cadr (hons-get 'req-valid-seen shell)))
         (equal (cadr (hons-get 'address route)) (cadr (hons-get 'req-address-seen shell)))
         (equal (cadr (hons-get 'outer-ready-seen route)) (cadr (hons-get 'reader-req-ready shell)))
         (equal (cadr (hons-get 'outer-response-seen route)) (cadr (hons-get 'reader-rsp-valid shell)))
         (equal (cadr (hons-get 'response-ready route)) (cadr (hons-get 'rsp-ready-seen shell)))
         (equal (cadr (hons-get 'response-word route)) (cadr (hons-get 'reader-data shell)))
         (equal (cadr (hons-get 'response-fault route)) (cadr (hons-get 'reader-fault shell)))))
  :hints (("Goal"
           :in-theory (enable fq468-tied-metadata-route-fsm-output-map
                              fq468-tied-metadata-reader-fsm-output-map fq468-embedding-memory-edge-fsm-output-map)))
  :rule-classes nil)
