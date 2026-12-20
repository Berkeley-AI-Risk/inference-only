(in-package "SV")

(include-book "embedding-auth-bank-route"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "std/strings/decimal" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-prove-physical-bank-read-gate (bank)
  (let* ((suffix (str::natstr bank))
         (path (concatenate 'string "u_machine.u_auth.g_bank[" suffix "].u_bank."))
         (view (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-READ-GATE-" suffix) 'fq468))
         (data (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-READ-GATE-DATA-" suffix) 'fq468))
         (spec (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-READ-GATE-SPEC-" suffix) 'fq468))
         (algebra (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-READ-GATE-ALGEBRA-" suffix) 'fq468))
         (edge (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-VERIFIED-WEIGHT-READ-GATE-BANK-" suffix) 'fq468)))
    `(progn
       (defsvtv$ ,view :design *g50-board-design*
        :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
        :stages
        ((:label sample
          :inputs (("core_clk_i" 0))
          :overrides
          ((,(concatenate 'string path "state_q") phase :cond phase-test :output phase-seen)
           (,(concatenate 'string path "fault_o") fault :cond fault-test :output fault-seen)
           (,(concatenate 'string path "cancel_read_i") cancel :cond cancel-test :output cancel-seen)
           (,(concatenate 'string path "begin_valid_i") assign-page :cond begin-test :output begin-seen)
           (,(concatenate 'string path "valid_words_q") limit :cond limit-test :output limit-seen)
           (,(concatenate 'string path "read_valid_i") request :cond request-test :output request-seen)
           (,(concatenate 'string path "read_word_i") word :cond word-test :output word-seen)
           (,(concatenate 'string path "response_valid_q") buffered :cond buffered-test :output buffered-seen)
           (,(concatenate 'string path "response_ready_i") ready :cond ready-test :output ready-seen))
          :outputs
          ((,(concatenate 'string path "verified_o") verified)
           (,(concatenate 'string path "read_ready_o") read-ready)
           (,(concatenate 'string path "read_fire") read-fire)
           (,(concatenate 'string path "read_error") read-error)
           (,(concatenate 'string path "memory_read") memory-read)
           (,(concatenate 'string path "memory_read_address") memory-address)))))
       (def-svtv-data-export ,data)
       (make-event
        '(def-svtv-refinement ,view ,data
          :svtv-spec ,spec :inclusive-overridekeys t
          :fsm g50-candidate-board-fsm))
       (make-event
        '(def-svtv-generalized-thm ,algebra
          :svtv ,view :svtv-spec ,spec
          :input-vars () :spec-override-vars ()
          :override-vars (fault cancel assign-page limit request word buffered ready)
          :override-var-bindings ((phase 9))
          :unsigned-byte-hyps t
          :output-vars (verified read-ready read-fire read-error memory-read memory-address)
          :concl
          (let* ((open (and (equal fault 0) (equal cancel 0) (equal assign-page 0)
                            (or (equal buffered 0) (equal ready 1))))
                 (admit (and open (equal request 1))))
            (and (equal verified (if (equal fault 0) 1 0))
                 (equal read-ready (if open 1 0))
                 (equal read-fire (if admit 1 0))
                 (equal read-error (if (and admit (<= limit word)) 1 0))
                 (equal memory-read (if (and admit (< word limit)) 1 0))
                 (equal memory-address word)))))
       (make-event
        '(def-svtv-to-fsm-thm ,edge
          :svtv-spec-thmname ,algebra :eliminate-override-vars :all :rule-classes nil)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-prove-physical-bank-read-gate 0)
 (fq468-prove-physical-bank-read-gate 1)
 (fq468-prove-physical-bank-read-gate 2)
 (fq468-prove-physical-bank-read-gate 3))
