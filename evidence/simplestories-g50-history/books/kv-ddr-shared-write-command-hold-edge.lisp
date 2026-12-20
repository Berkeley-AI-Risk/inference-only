(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defund fq468-kv-ddr-shared-command-waits (app-edge ready)
  (not (and (equal app-edge 1) (equal ready 1))))

(defmacro fq468-define-kv-ddr-shared-write-command-hold-ports ()
  (let ((p "u_machine.u_shared.u_backend."))
    `(defsvtv$ fq468-kv-ddr-shared-write-command-hold-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("app_clk_i" 0) ("private_endpoint_req_ready_i" ready :hold 2))
         :overrides
         ((,(concatenate 'string p "reset_n") reset-low :cond rl-c :output reset-low-seen)
          (,(concatenate 'string p "enabled") enable-low :cond el-c :output enabled-low-seen)
          (,(concatenate 'string p "cmd_valid_q") valid :cond valid-c :output valid-seen)
          (,(concatenate 'string p "cmd_kv_q") owner :cond owner-c :output owner-seen)
          (,(concatenate 'string p "cmd_write_q") write :cond write-c :output write-seen)
          (,(concatenate 'string p "cmd_word_q") address :cond address-c :output address-seen)
          (,(concatenate 'string p "cmd_data_q") data :cond data-c :output data-seen))
         :outputs
         (("private_endpoint_req_valid_o" raw-valid)
          ("private_endpoint_req_write_o" raw-write)
          ("private_endpoint_req_word_address_o" raw-address)
          ("private_endpoint_req_write_data_o" raw-data)))
        (:label middle :inputs (("app_clk_i" app-edge))
         :overrides
         ((,(concatenate 'string p "reset_n") reset-rise :cond rr-c :output reset-rise-seen)
          (,(concatenate 'string p "enabled") enable-rise :cond er-c :output enabled-rise-seen)))
        (:label after :inputs (("app_clk_i" 0))
         :overrides
         ((,(concatenate 'string p "reset_n") reset-after :cond ra-c :output reset-after-seen))
         :outputs
         ((,(concatenate 'string p "cmd_valid_q") next-valid)
          (,(concatenate 'string p "cmd_kv_q") next-owner)
          (,(concatenate 'string p "cmd_write_q") next-write)
          (,(concatenate 'string p "cmd_word_q") next-address)
          (,(concatenate 'string p "cmd_data_q") next-data)))))))

(fq468-define-kv-ddr-shared-write-command-hold-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-kv-ddr-shared-write-command-hold-data)
 (make-event
  '(def-svtv-refinement fq468-kv-ddr-shared-write-command-hold-ports fq468-kv-ddr-shared-write-command-hold-data
     :svtv-spec fq468-kv-ddr-shared-write-command-hold-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-kv-ddr-shared-write-command-hold-algebra
     :svtv fq468-kv-ddr-shared-write-command-hold-ports :svtv-spec fq468-kv-ddr-shared-write-command-hold-spec
     :input-vars (app-edge ready) :spec-override-vars () :override-vars (address data)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                             (enable-low 1) (enable-rise 1) (valid 1) (owner 1) (write 1))
     :unsigned-byte-hyps t
     :hyp (fq468-kv-ddr-shared-command-waits app-edge ready)
     :enable (fq468-kv-ddr-shared-command-waits)
     :output-vars (raw-valid raw-write raw-address raw-data next-valid next-owner next-write next-address next-data)
     :concl (and (equal raw-valid 1) (equal raw-write 1) (equal raw-address address) (equal raw-data data)
                 (equal next-valid 1) (equal next-owner 1) (equal next-write 1)
                 (equal next-address address) (equal next-data data))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-shared-backend-holds-the-write-until-a-raw-transfer
     :svtv-spec-thmname fq468-kv-ddr-shared-write-command-hold-algebra
     :eliminate-override-vars :all :rule-classes nil)))
