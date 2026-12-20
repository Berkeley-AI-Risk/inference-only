(in-package "SV")

(include-book "embedding-auth-bank-buffer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "std/strings/decimal" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-prove-tagged-bank-service-edge (bank)
  (let* ((suffix (str::natstr bank))
         (path (concatenate 'string "u_machine.u_auth.g_bank[" suffix "].u_bank."))
         (view (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-SERVICE-EDGE-" suffix) 'fq468))
         (data (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-SERVICE-DATA-" suffix) 'fq468))
         (spec (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-SERVICE-SPEC-" suffix) 'fq468))
         (algebra (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-TAGGED-BANK-SERVICE-ALGEBRA-" suffix) 'fq468))
         (edge (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-SERVICE-TAKES-ITS-TAGGED-BANK-REGISTER-" suffix) 'fq468)))
    `(progn
       (defsvtv$ ,view :design *g50-board-design*
        :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
        :stages
        ((:label sample
          :inputs (("core_clk_i" 0))
          :overrides
          (("u_machine.u_auth.model_locked_i" lock :cond lock-test :output lock-seen)
           ("u_machine.u_auth.fault_o" fault :cond fault-test :output fault-seen)
           ("u_machine.u_auth.response_count_q" pending :cond pending-test :output pending-seen)
           ("u_machine.u_auth.response_source" source :cond source-test :output source-seen)
           ("u_machine.u_auth.response_ready_i" ready :cond ready-test :output ready-seen)
           (,(concatenate 'string path "state_q") phase :cond phase-test :output phase-seen)
           (,(concatenate 'string path "fault_o") bank-fault :cond bf-test :output bank-fault-seen)
           (,(concatenate 'string path "response_valid_q") buffered :cond buffer-test :output buffered-seen)
           (,(concatenate 'string path "read_data_q") word :cond word-test :output word-seen))
          :outputs
          (("u_machine.u_auth.response_data_o" delivered-word)
           ("u_machine.u_auth.response_valid_o" valid)
           ("u_machine.u_auth.response_fire" transfer)))))
       (def-svtv-data-export ,data)
       (make-event
        '(def-svtv-refinement ,view ,data
          :svtv-spec ,spec :inclusive-overridekeys t
          :fsm g50-candidate-board-fsm))
       (make-event
        '(def-svtv-generalized-thm ,algebra
          :svtv ,view :svtv-spec ,spec
          :input-vars () :spec-override-vars () :override-vars (pending word)
          :override-var-bindings ((lock 1) (fault 0) (source ,bank) (ready 1) (phase 9) (bank-fault 0) (buffered 1))
          :hyp (< 0 pending)
          :unsigned-byte-hyps t :output-vars (delivered-word valid transfer)
          :concl (and (equal delivered-word word) (equal valid 1) (equal transfer 1))))
       (make-event
        '(def-svtv-to-fsm-thm ,edge
          :svtv-spec-thmname ,algebra :eliminate-override-vars :all :rule-classes nil)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-prove-tagged-bank-service-edge 0)
 (fq468-prove-tagged-bank-service-edge 1)
 (fq468-prove-tagged-bank-service-edge 2)
 (fq468-prove-tagged-bank-service-edge 3))
