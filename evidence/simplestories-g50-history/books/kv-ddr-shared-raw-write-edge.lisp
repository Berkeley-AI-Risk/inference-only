(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-kv-ddr-shared-raw-write-ports ()
  (let ((p "u_machine.u_shared.u_backend."))
    `(defsvtv$ fq468-kv-ddr-shared-raw-write-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("app_clk_i" 0) ("private_endpoint_req_ready_i" 1 :hold 2))
         :overrides
         ((,(concatenate 'string p "reset_n") reset-low :cond reset-l-c :output reset-low-seen)
          (,(concatenate 'string p "enabled") enabled-low :cond enabled-l-c :output enabled-low-seen)
          (,(concatenate 'string p "cmd_valid_q") command :cond cmd-c :output command-seen)
          (,(concatenate 'string p "cmd_write_q") writing :cond write-c :output writing-seen)
          (,(concatenate 'string p "cmd_word_q") word :cond word-c :output word-seen)
          (,(concatenate 'string p "cmd_data_q") data :cond data-c :output data-seen)
          (,(concatenate 'string p "kv_response_q") previous :cond response-c :output previous-seen))
         :outputs
         (("private_endpoint_req_valid_o" raw-valid)
          ("private_endpoint_req_write_o" raw-write)
          ("private_endpoint_req_word_address_o" raw-address)
          ("private_endpoint_req_write_data_o" raw-data)
          (,(concatenate 'string p "raw_fire") raw-fire)))
        (:label middle :inputs (("app_clk_i" 1))
         :overrides
         ((,(concatenate 'string p "reset_n") reset-rise :cond reset-r-c :output reset-rise-seen)
          (,(concatenate 'string p "enabled") enabled-rise :cond enabled-r-c :output enabled-rise-seen)
          (,(concatenate 'string p "cmd_valid_q") command-rise :cond cmd-r-c :output command-rise-seen)
          (,(concatenate 'string p "cmd_write_q") writing-rise :cond write-r-c :output writing-rise-seen)
          (,(concatenate 'string p "raw_fire") fire-rise :cond fire-r-c :output fire-rise-seen)
          (,(concatenate 'string p "returning_kv") returning :cond returning-c :output returning-seen)))
        (:label after :inputs (("app_clk_i" 0))
         :overrides ((,(concatenate 'string p "reset_n") reset-after :cond reset-a-c :output reset-after-seen))
         :outputs ((,(concatenate 'string p "kv_response_q") next-response)))))))

(fq468-define-kv-ddr-shared-raw-write-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-kv-ddr-shared-raw-write-data)
 (make-event
  '(def-svtv-refinement fq468-kv-ddr-shared-raw-write-ports fq468-kv-ddr-shared-raw-write-data
     :svtv-spec fq468-kv-ddr-shared-raw-write-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-kv-ddr-shared-raw-write-algebra
     :svtv fq468-kv-ddr-shared-raw-write-ports :svtv-spec fq468-kv-ddr-shared-raw-write-spec
     :input-vars () :spec-override-vars () :override-vars (word data)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                             (enabled-low 1) (enabled-rise 1) (command 1) (writing 1)
                             (command-rise 1) (writing-rise 1) (previous 0)
                             (fire-rise 1) (returning 0))
     :unsigned-byte-hyps t :output-vars (raw-valid raw-write raw-address raw-data raw-fire next-response)
     :concl (and (equal raw-valid 1) (equal raw-write 1) (equal raw-address word) (equal raw-data data)
                 (equal raw-fire 1)
                 (equal next-response 1))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-raw-write-contact-presents-the-saved-command-and-starts-its-completion
     :svtv-spec-thmname fq468-kv-ddr-shared-raw-write-algebra
     :eliminate-override-vars :all :rule-classes nil)))
