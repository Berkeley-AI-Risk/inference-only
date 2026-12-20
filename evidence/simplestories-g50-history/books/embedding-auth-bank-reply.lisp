(in-package "SV")

(include-book "embedding-auth-bank-read-gate"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "std/strings/decimal" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-prove-physical-bank-reply (bank)
  (let* ((suffix (str::natstr bank))
         (path (concatenate 'string "u_machine.u_auth.g_bank[" suffix "].u_bank."))
         (view (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-REPLY-" suffix) 'fq468))
         (data (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-REPLY-DATA-" suffix) 'fq468))
         (spec (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-REPLY-SPEC-" suffix) 'fq468))
         (transfer (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-REPLY-TRANSFER-" suffix) 'fq468))
         (transfer-edge (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-READY-WEIGHT-BANK-UPDATES-REPLY-" suffix) 'fq468))
         (mux (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-REPLY-MUX-" suffix) 'fq468))
         (mux-edge (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-WEIGHT-BANK-FORWARDS-LIVE-REPLY-" suffix) 'fq468)))
    `(progn
       (defsvtv$ ,view :design *g50-board-design*
        :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
        :stages
        ((:label low
          :inputs (("core_clk_i" 0) ("reset_n_i" reset :hold t))
          :overrides
          ((,(concatenate 'string path "state_q") phase :cond phase-test :output phase-seen)
           (,(concatenate 'string path "fault_o") fault :cond fault-test :output fault-seen)
           (,(concatenate 'string path "protocol_error") error :cond error-test :output error-seen)
           (,(concatenate 'string path "begin_fire") assign-page :cond assign-test :output assign-seen)
           (,(concatenate 'string path "cancel_read_i") cancel :cond cancel-test :output cancel-seen)
           (,(concatenate 'string path "read_fire") admit :cond admit-test :output admit-seen)
           (,(concatenate 'string path "response_valid_q") buffered :cond buffered-test :output buffered-seen)
           (,(concatenate 'string path "response_ready_i") ready :cond ready-test :output ready-seen)
           (,(concatenate 'string path "read_data_q") word :cond word-test :output word-seen))
          :outputs
          ((,(concatenate 'string path "response_valid_o") live)
           (,(concatenate 'string path "response_data_o") reply)))
         (:label rise
          :inputs (("core_clk_i" 1))
          :overrides
          ((,(concatenate 'string path "fault_o") rise-fault :cond rf-test :output rise-fault-seen)))
         (:label after
          :inputs (("core_clk_i" 0))
          :outputs
          ((,(concatenate 'string path "state_q") next-phase)
           (,(concatenate 'string path "response_valid_q") next-buffered)))))
       (def-svtv-data-export ,data)
       (make-event
        '(def-svtv-refinement ,view ,data
          :svtv-spec ,spec :inclusive-overridekeys t
          :fsm g50-candidate-board-fsm))
       (make-event
        '(def-svtv-generalized-thm ,transfer
          :svtv ,view :svtv-spec ,spec
          :input-vars () :input-var-bindings ((reset 1)) :spec-override-vars ()
          :override-vars (cancel admit buffered ready)
          :override-var-bindings ((phase 9) (fault 0) (rise-fault 0) (error 0) (assign-page 0))
          :unsigned-byte-hyps t :output-vars (next-phase next-buffered)
          :concl
          (and (equal next-phase 9)
               (equal next-buffered (cond ((equal cancel 1) 0)
                                          ((and (equal buffered 1) (equal ready 0)) 1)
                                          (t admit))))))
       (make-event
        '(def-svtv-to-fsm-thm ,transfer-edge
          :svtv-spec-thmname ,transfer :eliminate-override-vars :all :rule-classes nil))
       (make-event
        '(def-svtv-generalized-thm ,mux
          :svtv ,view :svtv-spec ,spec
          :input-vars () :spec-override-vars () :override-vars (phase fault cancel buffered word)
          :unsigned-byte-hyps t :output-vars (live reply)
          :concl
          (let ((valid (and (equal phase 9) (equal fault 0) (equal cancel 0) (equal buffered 1))))
            (and (equal live (if valid 1 0)) (equal reply (if valid word 0))))))
       (make-event
        '(def-svtv-to-fsm-thm ,mux-edge
          :svtv-spec-thmname ,mux :eliminate-override-vars :all :rule-classes nil)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-prove-physical-bank-reply 0)
 (fq468-prove-physical-bank-reply 1)
 (fq468-prove-physical-bank-reply 2)
 (fq468-prove-physical-bank-reply 3))
