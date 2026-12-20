(in-package "SV")

(include-book "embedding-auth-bank-storage"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "centaur/sv/svtv/override-part-selects" :dir :system))
(local (include-book "std/strings/decimal" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-prove-bank-write-port (bank)
  (let* ((suffix (str::natstr bank))
         (path (concatenate 'string "u_machine.u_auth.g_bank[" suffix "].u_bank."))
         (view (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-WRITE-" suffix) 'fq468))
         (data (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-WRITE-DATA-" suffix) 'fq468))
         (spec (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-WRITE-SPEC-" suffix) 'fq468))
         (write-algebra (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-WRITE-ALGEBRA-" suffix) 'fq468))
         (hold-algebra (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-WRITE-HOLD-ALGEBRA-" suffix) 'fq468))
         (write-edge (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-BANK-WRITE-UPDATES-ADDRESSED-CELL-" suffix) 'fq468))
         (hold-edge (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-BANK-WRITE-PRESERVES-UNTOUCHED-CELL-" suffix) 'fq468)))
    `(progn
       (defsvtv$ ,view :design *g50-board-design*
        :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
        :stages
        ((:label low
          :inputs (("core_clk_i" 0))
          :overrides
          ((,(concatenate 'string path "memory_write") write-enable :cond write-test :output write-seen)
           (,(concatenate 'string path "fill_count_q") count :cond count-test :output count-seen)
           (,(concatenate 'string path "memory_write_data") word :cond word-test :output word-seen)
           (,(concatenate 'string path "memory_q") page :cond page-test :output page-seen)))
         (:label rise
          :inputs (("core_clk_i" 1))
          :overrides
          ((,(concatenate 'string path "memory_write") rise-write :cond rise-write-test :output rise-write-seen)
           (,(concatenate 'string path "fill_count_q") rise-count :cond rise-count-test :output rise-count-seen)
           (,(concatenate 'string path "memory_write_data") rise-word :cond rise-word-test :output rise-word-seen)))
         (:label after
          :inputs (("core_clk_i" 0))
          :outputs ((,(concatenate 'string path "memory_q") next-page)))))
       (def-svtv-data-export ,data)
       (make-event
        '(def-svtv-refinement ,view ,data
          :svtv-spec ,spec :inclusive-overridekeys t
          :fsm g50-candidate-board-fsm))
       (make-event
        '(def-svtv-generalized-thm ,write-algebra
          :svtv ,view :svtv-spec ,spec
          :input-vars () :spec-override-vars () :override-vars (count word)
          :override-var-bindings ((write-enable 1) (rise-write 1) (rise-count count) (rise-word word))
          :lemma-args (:counterexample-analysis-enabledp nil)
          :unsigned-byte-hyps t :output-vars (next-page)
          :output-parts ((4vec-part-select (* 256 (- 127 (loghead 7 count))) 256 next-page))
          :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
          :concl (equal (4vec-part-select (* 256 (- 127 (loghead 7 count))) 256 next-page) word)))
       (make-event
        '(def-svtv-to-fsm-thm ,write-edge
          :svtv-spec-thmname ,write-algebra :eliminate-override-vars :all :rule-classes nil))
       (make-event
        '(def-svtv-generalized-thm ,hold-algebra
          :svtv ,view :svtv-spec ,spec
          :input-vars () :spec-override-vars () :override-vars (write-enable count)
          :override-var-bindings ((page (4vec hi lo)) (rise-write write-enable) (rise-count count))
          :lemma-svtv-run-args (:boolvars nil)
          :lemma-args (:counterexample-analysis-enabledp nil)
          :unsigned-byte-hyps t :output-vars (next-page)
          :output-parts ((4vec-part-select (* 256 (- 127 row)) 256 next-page))
          :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
          :hyp (and (unsigned-byte-p 7 row)
                    (unsigned-byte-p 32768 hi) (unsigned-byte-p 32768 lo)
                    (or (equal write-enable 0) (not (equal row (loghead 7 count))))
                    (integerp (4vec-part-select (* 256 (- 127 row)) 256 (4vec hi lo))))
          :concl (equal (4vec-part-select (* 256 (- 127 row)) 256 next-page)
                        (4vec-part-select (* 256 (- 127 row)) 256 (4vec hi lo)))))
       (make-event
        '(def-svtv-to-fsm-thm ,hold-edge
          :svtv-spec-thmname ,hold-algebra :eliminate-override-vars :all :rule-classes nil)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-prove-bank-write-port 0)
 (fq468-prove-bank-write-port 1)
 (fq468-prove-bank-write-port 2)
 (fq468-prove-bank-write-port 3))
