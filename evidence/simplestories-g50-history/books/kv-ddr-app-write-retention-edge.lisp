(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defund fq468-kv-ddr-app-waits-for-endpoint (app-edge ready)
  (not (and (equal app-edge 1) (equal ready 1))))

(defmacro fq468-define-kv-ddr-app-write-retention-ports ()
  (let ((p "u_machine.u_boundary.app_boundary_i."))
    `(defsvtv$ fq468-kv-ddr-app-write-retention-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("app_clk_i" 0))
         :overrides
         ((,(concatenate 'string p "reset_n_i") reset-low :cond reset-l-c :output reset-low-seen)
          (,(concatenate 'string p "terminal_fault_now") fault-low :cond fault-l-c :output fault-low-seen)
          (,(concatenate 'string p "state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string p "offer_q") offered :cond offer-c :output offered-seen)
          (,(concatenate 'string p "offer_reject_q") rejected :cond reject-c :output rejected-seen)
          (,(concatenate 'string p "offer_poison_q") poisoned :cond poison-c :output poisoned-seen)
          (,(concatenate 'string p "offer_kind_q") kind :cond kind-c :output kind-seen)
          (,(concatenate 'string p "offer_epoch_q") epoch :cond epoch-c :output epoch-seen)
          (,(concatenate 'string p "offer_write_q") writing :cond writing-c :output writing-seen)
          (,(concatenate 'string p "offer_address_q") address :cond address-c :output address-seen)
          (,(concatenate 'string p "offer_write_data_q") data :cond data-c :output data-seen)
          (,(concatenate 'string p "endpoint_req_ready_i") ready :cond ready-c :output ready-seen))
         :outputs
         ((,(concatenate 'string p "req_ready_o") typed-ready)
          (,(concatenate 'string p "endpoint_req_valid_o") endpoint-valid)
          (,(concatenate 'string p "endpoint_req_word_address_o") endpoint-address)
          (,(concatenate 'string p "endpoint_req_write_o") endpoint-write)
          (,(concatenate 'string p "endpoint_req_write_data_o") endpoint-data)))
        (:label middle :inputs (("app_clk_i" app-edge))
         :overrides
         ((,(concatenate 'string p "reset_n_i") reset-rise :cond reset-r-c :output reset-rise-seen)
          (,(concatenate 'string p "terminal_fault_now") fault-rise :cond fault-r-c :output fault-rise-seen)
          (,(concatenate 'string p "endpoint_req_ready_i") ready-rise :cond ready-r-c :output ready-rise-seen)))
        (:label after :inputs (("app_clk_i" 0))
         :overrides ((,(concatenate 'string p "reset_n_i") reset-after :cond reset-a-c :output reset-after-seen))
         :outputs
         ((,(concatenate 'string p "state_q") next-phase)
          (,(concatenate 'string p "offer_q") next-offered)
          (,(concatenate 'string p "offer_reject_q") next-rejected)
          (,(concatenate 'string p "offer_poison_q") next-poisoned)
          (,(concatenate 'string p "offer_kind_q") next-kind)
          (,(concatenate 'string p "offer_epoch_q") next-epoch)
          (,(concatenate 'string p "offer_write_q") next-writing)
          (,(concatenate 'string p "offer_address_q") next-address)
          (,(concatenate 'string p "offer_write_data_q") next-data)))))))

(fq468-define-kv-ddr-app-write-retention-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-kv-ddr-app-write-retention-data)
 (make-event
  '(def-svtv-refinement fq468-kv-ddr-app-write-retention-ports fq468-kv-ddr-app-write-retention-data
     :svtv-spec fq468-kv-ddr-app-write-retention-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-kv-ddr-app-write-retention-algebra
     :svtv fq468-kv-ddr-app-write-retention-ports :svtv-spec fq468-kv-ddr-app-write-retention-spec
     :input-vars (app-edge) :spec-override-vars () :override-vars (epoch address data ready)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1) (fault-low 0) (fault-rise 0)
                             (phase 0) (offered 1) (rejected 0) (poisoned 0) (kind 1) (writing 1)
                             (ready-rise ready))
     :unsigned-byte-hyps t
     :hyp (fq468-kv-ddr-app-waits-for-endpoint app-edge ready)
     :enable (fq468-kv-ddr-app-waits-for-endpoint)
     :output-vars (typed-ready endpoint-valid endpoint-address endpoint-write endpoint-data
                   next-phase next-offered next-rejected next-poisoned next-kind next-epoch
                   next-writing next-address next-data)
     :concl (and (equal typed-ready ready)
                 (equal endpoint-valid 1) (equal endpoint-address address)
                 (equal endpoint-write 1) (equal endpoint-data data)
                 (equal next-phase 0) (equal next-offered 1)
                 (equal next-rejected 0) (equal next-poisoned 0) (equal next-kind 1)
                 (equal next-epoch epoch) (equal next-writing 1)
                 (equal next-address address) (equal next-data data))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-app-keeps-a-qualified-write-offer-through-an-endpoint-stall
     :svtv-spec-thmname fq468-kv-ddr-app-write-retention-algebra
     :eliminate-override-vars :all :rule-classes nil)))
