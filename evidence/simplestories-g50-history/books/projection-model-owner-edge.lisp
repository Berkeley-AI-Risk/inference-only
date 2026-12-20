(in-package "SV")

(include-book "projection-model-owner-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-datapath-ddr-view ()
  (let ((path "u_machine.u_machine.u_six_layers.u_datapath.")
        (job "u_machine.u_machine.u_six_layers.u_datapath.u_projection."))
    `(defsvtv$ fq468-datapath-ddr-edge :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string path "rst_n") reset :cond reset-c :output reset-seen)
          (,(concatenate 'string path "ddr_admission_live") live :cond live-c :output admission-live)
          (,(concatenate 'string path "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string path "fault_q") fault :cond fault-c :output fault-seen)
          (,(concatenate 'string path "upstream_fault_i") upstream :cond upstream-c :output upstream-seen)
          (,(concatenate 'string path "ddr_arbiter_fault_q") arbiter-fault :cond arb-fault-c :output arbiter-fault-seen)
          (,(concatenate 'string path "ddr_owner_q") owner :cond owner-c :output ddr-owner)
          (,(concatenate 'string path "ddr_pending_q") pending :cond pending-c :output ddr-pending)
          (,(concatenate 'string path "projection_word_req_valid") p-valid :cond pv-c :output projection-request-valid)
          (,(concatenate 'string path "lookup_word_req_valid") l-valid :cond lv-c :output lookup-request-valid)
          (,(concatenate 'string path "projection_word_req_index") p-address :cond pa-c :output projection-address)
          (,(concatenate 'string path "private_word_req_ready_i") service-ready :cond sr-c :output word-request-ready)
          (,(concatenate 'string path "private_word_rsp_valid_i") service-valid :cond sv-c :output word-response-valid)
          (,(concatenate 'string path "private_word_rsp_fault_i") response-fault :cond sf-c :output word-response-fault)
          (,(concatenate 'string path "projection_word_rsp_ready") p-ready :cond pr-c :output projection-response-ready)
          (,(concatenate 'string path "lookup_word_rsp_ready") l-ready :cond lr-c :output lookup-response-ready)
          (,(concatenate 'string path "ddr_request_fire") request :cond request-c :output word-request-take)
          (,(concatenate 'string path "ddr_response_fire") response :cond response-c :output word-response-take))
         :outputs
         ((,(concatenate 'string path "private_word_req_valid_o") word-request-valid)
          (,(concatenate 'string path "private_word_req_index_o") word-address)
          (,(concatenate 'string path "private_word_rsp_ready_o") word-response-ready)
          (,(concatenate 'string path "private_word_rsp_data_i") word-response-word)
          (,(concatenate 'string path "projection_word_req_ready") projection-request-ready)
          (,(concatenate 'string path "lookup_word_req_ready") lookup-request-ready)
          (,(concatenate 'string path "projection_word_rsp_valid") projection-response-valid)
          (,(concatenate 'string path "lookup_word_rsp_valid") lookup-response-valid)
          (,(concatenate 'string job "private_word_rsp_data_i") projection-response-word)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,(concatenate 'string path "rst_n") rise-reset :cond rise-reset-c :output rise-reset-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,(concatenate 'string path "rst_n") after-reset :cond after-reset-c :output after-reset-seen))
         :outputs ((,(concatenate 'string path "ddr_owner_q") next-owner)
                   (,(concatenate 'string path "ddr_pending_q") next-pending)))))))

(fq468-define-datapath-ddr-view)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-datapath-ddr-data)
 (make-event
  '(def-svtv-refinement fq468-datapath-ddr-edge fq468-datapath-ddr-data
    :svtv-spec fq468-datapath-ddr-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-datapath-ddr-admission-gates-algebra
    :svtv fq468-datapath-ddr-edge :svtv-spec fq468-datapath-ddr-spec
    :input-vars () :spec-override-vars ()
    :override-vars (clear fault upstream arbiter-fault service-valid response-fault)
    :unsigned-byte-hyps t :output-vars (admission-live)
    :concl (equal admission-live
                  (if (and (equal clear 0) (equal fault 0) (equal upstream 0) (equal arbiter-fault 0)
                           (or (equal service-valid 0) (equal response-fault 0))) 1 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-datapath-clear-and-fault-close-new-model-admission
    :svtv-spec-thmname fq468-datapath-ddr-admission-gates-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-datapath-ddr-handshake-algebra
    :svtv fq468-datapath-ddr-edge :svtv-spec fq468-datapath-ddr-spec
    :input-vars () :spec-override-vars ()
    :override-vars (live owner pending p-valid l-valid service-ready service-valid p-ready l-ready)
    :unsigned-byte-hyps t
    :output-vars (word-request-take word-response-take projection-request-ready lookup-request-ready
                  projection-response-valid lookup-response-valid)
    :concl
    (let* ((choose-projection (and (equal live 1) (equal p-valid 1) (equal l-valid 0)
                                   (or (equal owner 0) (and (equal owner 1) (< pending 8)))))
           (choose-lookup (and (equal live 1) (equal owner 0) (equal l-valid 1) (equal p-valid 0)))
           (response-ready (cond ((equal owner 1) p-ready) ((equal owner 2) l-ready) (t 0))))
      (and (equal projection-request-ready (if choose-projection service-ready 0))
           (equal lookup-request-ready (if choose-lookup service-ready 0))
           (equal word-request-take (if (and (or choose-projection choose-lookup) (equal service-ready 1)) 1 0))
           (equal word-response-take (if (and (equal service-valid 1) (equal response-ready 1)) 1 0))
           (equal projection-response-valid (if (equal owner 1) service-valid 0))
           (equal lookup-response-valid (if (equal owner 2) service-valid 0))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-datapath-ddr-handshakes-use-the-retained-owner
    :svtv-spec-thmname fq468-datapath-ddr-handshake-algebra :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-datapath-ddr-address-algebra
    :svtv fq468-datapath-ddr-edge :svtv-spec fq468-datapath-ddr-spec
    :input-vars () :spec-override-vars () :override-vars (owner pending p-address)
    :override-var-bindings ((live 1) (p-valid 1) (l-valid 0))
    :unsigned-byte-hyps t :output-vars (word-address)
    :hyp (or (equal owner 0) (and (equal owner 1) (< pending 8)))
    :concl (equal word-address p-address)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-datapath-ddr-projection-request-keeps-its-address
    :svtv-spec-thmname fq468-datapath-ddr-address-algebra :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-datapath-ddr-owner-clock-algebra
    :svtv fq468-datapath-ddr-edge :svtv-spec fq468-datapath-ddr-spec
    :input-vars () :spec-override-vars () :override-vars (owner pending request response p-valid)
    :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1))
    :unsigned-byte-hyps t :output-vars (next-owner next-pending)
    :hyp (implies (equal owner 0) (equal response 0))
    :concl
    (let ((admitted (if (equal request 1) (if (equal p-valid 1) 1 2) 0)))
      (and (equal next-owner (fq468-projection-ddr-next-owner owner pending admitted (equal response 1)))
           (equal next-pending (loghead 4 (fq468-projection-ddr-next-count pending admitted (equal response 1))))))
    :enable (fq468-projection-ddr-next-owner fq468-projection-ddr-next-count)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-datapath-ddr-owner-and-count-update-from-transfers
    :svtv-spec-thmname fq468-datapath-ddr-owner-clock-algebra :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-datapath-ddr-reset-algebra
    :svtv fq468-datapath-ddr-edge :svtv-spec fq468-datapath-ddr-spec
    :input-vars () :spec-override-vars () :override-vars ()
    :override-var-bindings ((reset 0) (rise-reset 0) (after-reset 0))
    :output-vars (next-owner next-pending)
    :hyp t :concl (and (equal next-owner 0) (equal next-pending 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-datapath-ddr-reset-empties-ownership
    :svtv-spec-thmname fq468-datapath-ddr-reset-algebra :eliminate-override-vars :all :rule-classes nil)))

(defthm fq468-g50-datapath-projects-the-physical-payload-and-ownership-registers
  (let ((datapath (fq468-datapath-ddr-edge-fsm-output-map)))
    (and (equal (cadr (hons-get 'word-response-word datapath)) (cadr (hons-get 'projection-response-word datapath)))
         (equal (cadr (hons-get 'ddr-owner datapath)) (cadr (hons-get 'next-owner datapath)))
         (equal (cadr (hons-get 'ddr-pending datapath)) (cadr (hons-get 'next-pending datapath)))))
  :hints (("Goal" :in-theory (enable fq468-datapath-ddr-edge-fsm-output-map)))
  :rule-classes nil)

(defund fq468-datapath-ddr-clock-domain (map k envs outs)
  (let ((owner (fq468-frame-buffer-pin map 'ddr-owner k outs))
        (count (fq468-frame-buffer-pin map 'ddr-pending k outs)))
    (and (fq468-clock (fq468-datapath-ddr-edge-fsm-constraints) k envs outs)
         (equal (fq468-frame-buffer-pin map 'reset-seen k outs) 1)
         (equal (fq468-frame-buffer-pin map 'rise-reset-seen (+ 1 k) outs) 1)
         (equal (fq468-frame-buffer-pin map 'after-reset-seen (+ 2 k) outs) 1)
         (or (and (equal owner 0) (equal count 0))
             (and (equal owner 1) (natp count) (< 0 count) (<= count 8))
             (and (equal owner 2) (equal count 1)))
         (unsigned-byte-p 1 (fq468-frame-buffer-pin map 'admission-live k outs))
         (unsigned-byte-p 1 (fq468-frame-buffer-pin map 'projection-request-valid k outs))
         (unsigned-byte-p 1 (fq468-frame-buffer-pin map 'lookup-request-valid k outs))
         (unsigned-byte-p 1 (fq468-frame-buffer-pin map 'word-request-ready k outs))
         (unsigned-byte-p 1 (fq468-frame-buffer-pin map 'word-response-valid k outs))
         (unsigned-byte-p 1 (fq468-frame-buffer-pin map 'projection-response-ready k outs))
         (unsigned-byte-p 1 (fq468-frame-buffer-pin map 'lookup-response-ready k outs))
         (implies (fq468-projection-ddr-transfer-p 'projection-request-valid 'projection-request-ready map k outs)
                  (unsigned-byte-p 19 (fq468-frame-buffer-pin map 'projection-address k outs))))))

(defthm fq468-g50-datapath-ddr-offers-the-sampled-ownership-clock
  (let ((outs (fq468-outputs envs initst))
        (map (fq468-datapath-ddr-edge-fsm-output-map)))
    (implies (fq468-datapath-ddr-clock-domain map k envs outs)
             (fq468-projection-ddr-clock map k outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-datapath-projects-the-physical-payload-and-ownership-registers)
                 (:instance fq468-g50-datapath-ddr-handshakes-use-the-retained-owner
                   (base-cycle k))
                 (:instance fq468-g50-datapath-ddr-projection-request-keeps-its-address
                   (base-cycle k))
                 (:instance fq468-g50-datapath-ddr-owner-and-count-update-from-transfers
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-datapath-ddr-clock-domain fq468-projection-ddr-clock fq468-projection-ddr-admissible
                            fq468-projection-ddr-next-owner fq468-projection-ddr-next-count
                            fq468-projection-ddr-admission-owner fq468-projection-ddr-retiring-p
                            fq468-projection-ddr-transfer-p fq468-frame-buffer-pin fq468-clock fq468-outputs
                            fq468-datapath-ddr-edge-fsm-output-map unsigned-byte-p integer-range-p acl2::loghead-identity)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take loghead
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)
