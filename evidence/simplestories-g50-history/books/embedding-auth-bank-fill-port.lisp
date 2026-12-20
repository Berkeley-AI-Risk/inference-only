(in-package "SV")

(include-book "embedding-auth-bank-read-gate"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "std/strings/decimal" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-prove-bank-fill-port (bank)
  (let* ((suffix (str::natstr bank))
         (path (concatenate 'string "u_machine.u_auth.g_bank[" suffix "].u_bank."))
         (view (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-FILL-PORT-" suffix) 'fq468))
         (data (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-FILL-PORT-DATA-" suffix) 'fq468))
         (spec (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-FILL-PORT-SPEC-" suffix) 'fq468))
         (algebra (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-FILL-PORT-ALGEBRA-" suffix) 'fq468))
         (physical (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-BANK-FILL-AND-PADDING-DRIVE-WRITE-PORT-" suffix) 'fq468)))
    `(progn
       (defsvtv$ ,view :design *g50-board-design*
        :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
        :stages
        ((:label sample
          :inputs (("core_clk_i" 0))
          :overrides
          ((,(concatenate 'string path "state_q") phase :cond phase-test :output phase-seen)
           (,(concatenate 'string path "fault_o") fault :cond fault-test :output fault-seen)
           (,(concatenate 'string path "fill_valid_i") valid :cond valid-test :output valid-seen)
           (,(concatenate 'string path "fill_data_i") word :cond word-test :output word-seen)
           (,(concatenate 'string path "fill_count_q") count :cond count-test :output count-seen)
           (,(concatenate 'string path "valid_words_q") limit :cond limit-test :output limit-seen)
           (,(concatenate 'string path "fill_last_i") last-word :cond last-test :output last-seen))
          :outputs
          ((,(concatenate 'string path "fill_ready_o") ready)
           (,(concatenate 'string path "fill_fire") take-word)
           (,(concatenate 'string path "fill_error") bad-last)
           (,(concatenate 'string path "memory_write") write-enable)
           (,(concatenate 'string path "memory_write_data") write-data)
           (,(concatenate 'string path "fill_count_q[6:0]") write-address)))))
       (def-svtv-data-export ,data)
       (make-event
        '(def-svtv-refinement ,view ,data
          :svtv-spec ,spec :inclusive-overridekeys t
          :fsm g50-candidate-board-fsm))
       (make-event
        '(def-svtv-generalized-thm ,algebra
          :svtv ,view :svtv-spec ,spec
          :input-vars () :spec-override-vars () :override-vars (phase fault valid word count limit last-word)
          :unsigned-byte-hyps t :output-vars (ready take-word bad-last write-enable write-data)
          :concl (let* ((open (and (equal fault 0) (equal phase 1)))
                        (take (and open (equal valid 1)))
                        (last (if (equal count (loghead 8 (- limit 1))) 1 0)))
                   (and (equal ready (if open 1 0))
                        (equal take-word (if take 1 0))
                        (equal bad-last (if (and take (not (equal last-word last))) 1 0))
                        (equal write-enable (if (or take (equal phase 2)) 1 0))
                        (equal write-data (if take word 0))))))
       (make-event
        '(def-svtv-to-fsm-thm ,physical
          :svtv-spec-thmname ,algebra :eliminate-override-vars :all :rule-classes nil)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-prove-bank-fill-port 0)
 (fq468-prove-bank-fill-port 1)
 (fq468-prove-bank-fill-port 2)
 (fq468-prove-bank-fill-port 3))
