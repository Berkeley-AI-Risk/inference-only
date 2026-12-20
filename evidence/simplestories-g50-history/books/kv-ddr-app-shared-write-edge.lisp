(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-kv-ddr-app-shared-write-ports ()
  (let ((p "u_machine.")
        (a "u_machine.u_shared."))
    `(defsvtv$ fq468-kv-ddr-app-shared-write-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("app_clk_i" 0))
         :overrides
         ((,(concatenate 'string p "app_runtime_reset_n") reset-low :cond reset-l-c :output reset-low-seen)
          (,(concatenate 'string p "kv_write_pending_q") pending :cond pending-c :output pending-seen)
          (,(concatenate 'string p "private_kv_req_valid_o") offer :cond offer-c :output offer-seen)
          (,(concatenate 'string p "private_kv_req_write_o") writing :cond write-c :output writing-seen)
          (,(concatenate 'string p "shared_kv_req_ready") ready :cond ready-c :output ready-seen)
          (,(concatenate 'string p "shared_kv_rsp_valid") reply :cond reply-c :output reply-seen)
          (,(concatenate 'string p "private_kv_rsp_ready_o") reply-ready :cond rr-c :output reply-ready-seen))
         :outputs
         ((,(concatenate 'string p "private_kv_req_ready_i") typed-ready)
          (,(concatenate 'string p "private_kv_rsp_valid_i") typed-reply)
          (,(concatenate 'string p "shared_kv_rsp_ready") shared-reply-ready)
          (,(concatenate 'string a "kv_admit") admitted)
          (,(concatenate 'string a "kv_retire") retired)))
        (:label middle :inputs (("app_clk_i" app-edge))
         :overrides
         ((,(concatenate 'string p "app_runtime_reset_n") reset-rise :cond reset-r-c :output reset-rise-seen)
          (,(concatenate 'string p "private_kv_req_valid_o") offer-rise :cond offer-r-c :output offer-rise-seen)
          (,(concatenate 'string p "private_kv_req_write_o") writing-rise :cond write-r-c :output writing-rise-seen)
          (,(concatenate 'string p "shared_kv_req_ready") ready-rise :cond ready-r-c :output ready-rise-seen)
          (,(concatenate 'string p "shared_kv_rsp_valid") reply-rise :cond reply-r-c :output reply-rise-seen)))
        (:label after :inputs (("app_clk_i" 0))
         :overrides ((,(concatenate 'string p "app_runtime_reset_n") reset-after :cond reset-a-c :output reset-after-seen))
         :outputs ((,(concatenate 'string p "kv_write_pending_q") next-pending)))))))

(fq468-define-kv-ddr-app-shared-write-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-kv-ddr-app-shared-write-data)
 (make-event
  '(def-svtv-refinement fq468-kv-ddr-app-shared-write-ports fq468-kv-ddr-app-shared-write-data
     :svtv-spec fq468-kv-ddr-app-shared-write-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-kv-ddr-app-shared-write-algebra
     :svtv fq468-kv-ddr-app-shared-write-ports :svtv-spec fq468-kv-ddr-app-shared-write-spec
     :input-vars (app-edge) :spec-override-vars ()
     :override-vars (pending offer ready reply reply-ready)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1) (writing 1) (writing-rise 1)
                             (offer-rise offer) (ready-rise ready) (reply-rise reply))
     :unsigned-byte-hyps t
     :output-vars (typed-ready typed-reply shared-reply-ready admitted retired next-pending)
     :concl (let* ((admit (and (equal pending 0) (equal offer 1) (equal ready 1)))
                   (ack (and (equal pending 1) (equal reply 1)))
                   (write-pending (if (equal app-edge 1)
                                      (cond (ack 0) (admit 1) (t pending))
                                    pending)))
              (and (equal admitted (if admit 1 0))
                   (equal typed-ready (if ack 1 0))
                   (equal typed-reply (if (and (equal pending 0) (equal reply 1)) 1 0))
                   (equal shared-reply-ready (if (or (equal pending 1) (equal reply-ready 1)) 1 0))
                   (equal retired (if (and (equal reply 1)
                                           (or (equal pending 1) (equal reply-ready 1)))
                                      1 0))
                   (equal next-pending write-pending)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-shared-app-write-is-admitted-once-and-acknowledged-on-return
     :svtv-spec-thmname fq468-kv-ddr-app-shared-write-algebra
     :eliminate-override-vars :all :rule-classes nil)))
