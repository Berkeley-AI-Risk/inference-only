(in-package "SV")

(include-book "embedding-auth-ddr-to-bank-port"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "std/strings/decimal" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-prove-bank-fill-route (bank)
  (let* ((suffix (str::natstr bank))
         (path (concatenate 'string "u_machine.u_auth.g_bank[" suffix "].u_bank."))
         (view (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-FILL-ROUTE-" suffix) 'fq468))
         (data (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-FILL-ROUTE-DATA-" suffix) 'fq468))
         (spec (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-FILL-ROUTE-SPEC-" suffix) 'fq468))
         (probes (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-FILL-ROUTE-" suffix "-FSM-OUTPUT-MAP") 'fq468))
         (allocate (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-ALLOCATION-ROUTE-ALGEBRA-" suffix) 'fq468))
         (fill-algebra (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-FILL-ROUTE-ALGEBRA-" suffix) 'fq468))
         (allocate-edge (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-DDR-ALLOCATION-ASSIGNS-THE-SELECTED-BANK-" suffix) 'fq468))
         (allocate-page (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-SELECTED-BANK-PAGE-INPUT-IS-THE-DDR-FILL-PAGE-" suffix) 'fq468))
         (fill-edge (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-SELECTED-BANK-TAKES-EXACTLY-THE-ACCEPTED-DDR-RETURNS-" suffix) 'fq468)))
    `(progn
       (defsvtv$ ,view :design *g50-board-design*
        :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
        :stages
        ((:label sample
          :overrides
          (("u_machine.u_auth.model_locked_i" lock :cond lock-test :output lock-seen)
           ("u_machine.u_auth.fault_o" fault :cond fault-test :output fault-seen)
           ("u_machine.u_auth.dma_state_q" phase :cond phase-test :output phase-seen)
           ("u_machine.u_auth.fill_page_q" page :cond page-test :output page-seen)
           ("u_machine.u_auth.page_words_q" size :cond size-test :output size-seen)
           ("u_machine.u_auth.issued_q" issued :cond issued-test :output issued-seen)
           ("u_machine.u_auth.received_q" received :cond received-test :output received-seen)
           ("u_machine.u_auth.ddr_response_valid_i" valid :cond valid-test :output valid-seen)
           ("u_machine.u_auth.ddr_response_error_i" error :cond error-test :output error-seen)
           ("u_machine.u_auth.bank_begin_ready" begin-ready :cond begin-ready-test :output begin-ready-seen)
           (,(concatenate 'string path "state_q") bank-phase :cond bank-phase-test :output bank-phase-seen)
           (,(concatenate 'string path "fault_o") bank-fault :cond bank-fault-test :output bank-fault-seen))
          :outputs
          (("u_machine.u_auth.ddr_response_fire" receive)
           (,(concatenate 'string path "begin_fire") assign-page)
           (,(concatenate 'string path "begin_page_i") new-page)
           (,(concatenate 'string path "fill_fire") take-word)
           (,(concatenate 'string path "fill_last_i") last-word)
           (,(concatenate 'string path "memory_write") write-enable)))))
       (def-svtv-data-export ,data)
       (make-event
        '(def-svtv-refinement ,view ,data
          :svtv-spec ,spec :inclusive-overridekeys t
          :fsm g50-candidate-board-fsm))
       (make-event
        '(def-svtv-generalized-thm ,allocate
          :svtv ,view :svtv-spec ,spec
          :input-vars () :spec-override-vars () :override-vars (page begin-ready)
          :override-var-bindings ((lock 1) (fault 0) (phase 3))
          :unsigned-byte-hyps t :output-vars (assign-page)
          :hyp (and (equal (loghead 2 page) ,bank) (< page 1774) (logbitp ,bank begin-ready))
          :concl (equal assign-page 1)))
       (make-event
        '(def-svtv-to-fsm-thm ,allocate-edge
          :svtv-spec-thmname ,allocate :eliminate-override-vars :all :rule-classes nil))
       (defthm ,allocate-page
         (equal (cadr (hons-get 'new-page (,probes)))
                (cadr (hons-get 'page-seen (,probes))))
         :hints (("Goal" :in-theory (enable ,probes)))
         :rule-classes nil)
       (make-event
        '(def-svtv-generalized-thm ,fill-algebra
          :svtv ,view :svtv-spec ,spec
          :input-vars () :spec-override-vars () :override-vars (page size issued received valid error)
          :override-var-bindings ((lock 1) (fault 0) (phase 4) (bank-phase 1) (bank-fault 0))
          :unsigned-byte-hyps t :output-vars (receive assign-page take-word last-word write-enable)
          :hyp (and (equal (loghead 2 page) ,bank) (< page 1774)
                    (<= received issued) (<= issued size) (<= size 128) (< 0 size))
          :concl (let ((accept (if (and (equal valid 1) (equal error 0) (< received issued)) 1 0)))
                   (and (equal receive accept) (equal assign-page 0)
                        (equal take-word accept) (equal write-enable accept)
                        (equal last-word (if (equal (+ 1 received) size) 1 0))))))
       (make-event
        '(def-svtv-to-fsm-thm ,fill-edge
          :svtv-spec-thmname ,fill-algebra :eliminate-override-vars :all :rule-classes nil)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-prove-bank-fill-route 0)
 (fq468-prove-bank-fill-route 1)
 (fq468-prove-bank-fill-route 2)
 (fq468-prove-bank-fill-route 3))
