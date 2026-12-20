(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defund fq468-kv-ddr-command-slot-can-save-data (valid ready)
  (or (equal valid 0) (equal ready 1)))

(defmacro fq468-define-kv-ddr-shared-write-command-ports ()
  (let ((p "u_machine.u_shared.u_backend."))
    `(defsvtv$ fq468-kv-ddr-shared-write-command-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("app_clk_i" 0) ("private_endpoint_req_ready_i" ready :hold 2))
         :overrides
         ((,(concatenate 'string p "reset_n") reset-low :cond reset-l-c :output reset-low-seen)
          (,(concatenate 'string p "enabled") enabled-low :cond enabled-l-c :output enabled-low-seen)
          (,(concatenate 'string p "cmd_valid_q") command :cond command-c :output command-seen)
          (,(concatenate 'string p "command_payload_room") room :cond room-c :output room-seen)
          (,(concatenate 'string p "take_kv") select-kv :cond select-c :output select-kv-seen)
          (,(concatenate 'string p "kv_fire") fire :cond fire-c :output fire-seen)
          (,(concatenate 'string p "kv_req_write_i") write :cond write-c :output write-seen)
          (,(concatenate 'string p "kv_req_word_i") address :cond address-c :output address-seen)
          (,(concatenate 'string p "kv_req_data_i") data :cond data-c :output data-seen)))
        (:label rise :inputs (("app_clk_i" 1))
         :overrides
         ((,(concatenate 'string p "reset_n") reset-rise :cond reset-r-c :output reset-rise-seen)
          (,(concatenate 'string p "enabled") enabled-rise :cond enabled-r-c :output enabled-rise-seen)
          (,(concatenate 'string p "command_payload_room") room-rise :cond room-r-c :output room-rise-seen)
          (,(concatenate 'string p "take_kv") select-rise :cond select-r-c :output select-rise-seen)
          (,(concatenate 'string p "kv_fire") fire-rise :cond fire-r-c :output fire-rise-seen)
          (,(concatenate 'string p "kv_req_write_i") write-rise :cond write-r-c :output write-rise-seen)
          (,(concatenate 'string p "kv_req_word_i") address-rise :cond address-r-c :output address-rise-seen)
          (,(concatenate 'string p "kv_req_data_i") data-rise :cond data-r-c :output data-rise-seen)))
        (:label after :inputs (("app_clk_i" 0))
         :overrides ((,(concatenate 'string p "reset_n") reset-after :cond reset-a-c :output reset-after-seen))
         :outputs
         ((,(concatenate 'string p "cmd_valid_q") next-command)
          (,(concatenate 'string p "cmd_kv_q") next-owner)
          (,(concatenate 'string p "cmd_write_q") next-writing)
          (,(concatenate 'string p "cmd_word_q") next-word)
          (,(concatenate 'string p "cmd_data_q") next-data)))))))

(fq468-define-kv-ddr-shared-write-command-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-kv-ddr-shared-write-command-data)
 (make-event
  '(def-svtv-refinement fq468-kv-ddr-shared-write-command-ports fq468-kv-ddr-shared-write-command-data
     :svtv-spec fq468-kv-ddr-shared-write-command-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-kv-ddr-shared-write-command-algebra
     :svtv fq468-kv-ddr-shared-write-command-ports :svtv-spec fq468-kv-ddr-shared-write-command-spec
     :input-vars (ready) :spec-override-vars () :override-vars (command address data)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                             (enabled-low 1) (enabled-rise 1)
                             (room 1) (room-rise 1) (select-kv 1) (select-rise 1) (fire 1) (fire-rise 1)
                             (write 1) (write-rise 1) (address-rise address) (data-rise data))
     :unsigned-byte-hyps t :output-vars (next-command next-owner next-writing next-word next-data)
     :enable (fq468-kv-ddr-command-slot-can-save-data)
     :hyp (fq468-kv-ddr-command-slot-can-save-data command ready)
     :concl (and (equal next-command 1) (equal next-owner 1) (equal next-writing 1)
                 (equal next-word address) (equal next-data data))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-shared-backend-saves-the-taken-queue-write-in-the-raw-command
     :svtv-spec-thmname fq468-kv-ddr-shared-write-command-algebra
     :eliminate-override-vars :all :rule-classes nil)))
