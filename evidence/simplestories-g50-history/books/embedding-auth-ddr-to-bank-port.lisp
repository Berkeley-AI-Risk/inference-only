(in-package "SV")

(include-book "embedding-auth-ddr-fill-control"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "std/strings/decimal" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-prove-ddr-return-to-selected-bank-port (bank)
  (let* ((suffix (str::natstr bank))
         (path (concatenate 'string "u_machine.u_auth.g_bank[" suffix "].u_bank."))
         (view (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-DDR-TO-BANK-PORT-" suffix) 'fq468))
         (data (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-DDR-TO-BANK-DATA-" suffix) 'fq468))
         (spec (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-DDR-TO-BANK-SPEC-" suffix) 'fq468))
         (algebra (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-DDR-TO-BANK-ALGEBRA-" suffix) 'fq468))
         (edge (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-DDR-RETURN-DRIVES-THE-PAGE-BANK-WRITE-PORT-" suffix) 'fq468)))
    `(progn
       (defsvtv$ ,view :design *g50-board-design*
        :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
        :stages
        ((:label sample
          :inputs (("core_clk_i" 0))
          :overrides
          (("u_machine.u_auth.model_locked_i" lock :cond lock-test :output lock-seen)
           ("u_machine.u_auth.fault_o" fault :cond fault-test :output fault-seen)
           ("u_machine.u_auth.dma_state_q" phase :cond phase-test :output phase-seen)
           ("u_machine.u_auth.fill_page_q" page :cond page-test :output page-seen)
           ("u_machine.u_auth.issued_q" issued :cond issued-test :output issued-seen)
           ("u_machine.u_auth.received_q" received :cond received-test :output received-seen)
           ("u_machine.u_auth.ddr_response_valid_i" valid :cond valid-test :output valid-seen)
           ("u_machine.u_auth.ddr_response_error_i" error :cond error-test :output error-seen)
           ("u_machine.u_auth.ddr_response_data_i" word :cond word-test :output word-seen)
           (,(concatenate 'string path "state_q") bank-phase :cond bp-test :output bank-phase-seen)
           (,(concatenate 'string path "fault_o") bank-fault :cond bf-test :output bank-fault-seen))
          :outputs
          (("u_machine.u_auth.ddr_response_fire" received-word)
           (,(concatenate 'string path "fill_fire") bank-take)
           (,(concatenate 'string path "memory_write") write-enable)
           (,(concatenate 'string path "memory_write_data") write-word)))))
       (def-svtv-data-export ,data)
       (make-event
        '(def-svtv-refinement ,view ,data
          :svtv-spec ,spec :inclusive-overridekeys t
          :fsm g50-candidate-board-fsm))
       (make-event
        '(def-svtv-generalized-thm ,algebra
          :svtv ,view :svtv-spec ,spec
          :input-vars () :spec-override-vars () :override-vars (page issued received word)
          :override-var-bindings ((lock 1) (fault 0) (phase 4) (valid 1) (error 0) (bank-phase 1) (bank-fault 0))
          :hyp (and (equal (loghead 2 page) ,bank) (< page 1774) (< received issued) (<= issued 128))
          :unsigned-byte-hyps t :output-vars (received-word bank-take write-enable write-word)
          :concl (and (equal received-word 1) (equal bank-take 1) (equal write-enable 1) (equal write-word word))))
       (make-event
        '(def-svtv-to-fsm-thm ,edge
          :svtv-spec-thmname ,algebra :eliminate-override-vars :all :rule-classes nil)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-prove-ddr-return-to-selected-bank-port 0)
 (fq468-prove-ddr-return-to-selected-bank-port 1)
 (fq468-prove-ddr-return-to-selected-bank-port 2)
 (fq468-prove-ddr-return-to-selected-bank-port 3))
