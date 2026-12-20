(in-package "SV")

(include-book "embedding-auth-bank-read-gate"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "std/strings/decimal" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defun fq468-auth-bank-cell (address page)
  (4vec-part-select (* 256 (- 127 address)) 256 page))

(defmacro fq468-prove-bank-storage-edge (bank)
  (let* ((suffix (str::natstr bank))
         (path (concatenate 'string "u_machine.u_auth.g_bank[" suffix "].u_bank."))
         (view (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-STORAGE-" suffix) 'fq468))
         (data (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-STORAGE-DATA-" suffix) 'fq468))
         (spec (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-STORAGE-SPEC-" suffix) 'fq468))
         (read-algebra (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-STORAGE-READ-ALGEBRA-" suffix) 'fq468))
         (hold-algebra (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-STORAGE-HOLD-ALGEBRA-" suffix) 'fq468))
         (read-edge (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-READ-LATCH-LOADS-THE-ADDRESSED-WORD-BANK-" suffix) 'fq468))
         (hold-edge (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-DISABLED-READ-HOLDS-THE-LATCH-BANK-" suffix) 'fq468)))
    `(progn
       (defsvtv$ ,view :design *g50-board-design*
        :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
        :stages
        ((:label low
          :inputs (("core_clk_i" 0))
          :overrides
          ((,(concatenate 'string path "memory_read") load-word :cond load-test :output load-seen)
           (,(concatenate 'string path "memory_read_address") address :cond address-test :output address-seen)
           (,(concatenate 'string path "memory_q") page :cond page-test :output page-seen)
           (,(concatenate 'string path "read_data_q") buffered :cond buffered-test :output buffered-seen)))
         (:label rise :inputs (("core_clk_i" 1)))
         (:label after
          :inputs (("core_clk_i" 0))
          :outputs ((,(concatenate 'string path "read_data_q") next-word)))))
       (def-svtv-data-export ,data)
       (make-event
        '(def-svtv-refinement ,view ,data
          :svtv-spec ,spec :inclusive-overridekeys t
          :fsm g50-candidate-board-fsm))
       (make-event
        '(def-svtv-generalized-thm ,read-algebra
          :svtv ,view :svtv-spec ,spec
          :input-vars () :spec-override-vars () :override-vars (address)
          :override-var-bindings ((load-word 1) (page (4vec hi lo)))
          :lemma-svtv-run-args (:boolvars nil)
          :unsigned-byte-hyps t :output-vars (next-word)
          :hyp (and (unsigned-byte-p 32768 hi) (unsigned-byte-p 32768 lo)
                    (integerp (fq468-auth-bank-cell address (4vec hi lo))))
          :concl (equal next-word (fq468-auth-bank-cell address (4vec hi lo)))))
       (make-event
        '(def-svtv-to-fsm-thm ,read-edge
          :svtv-spec-thmname ,read-algebra :eliminate-override-vars :all :rule-classes nil))
       (make-event
        '(def-svtv-generalized-thm ,hold-algebra
          :svtv ,view :svtv-spec ,spec
          :input-vars () :spec-override-vars () :override-vars (buffered)
          :override-var-bindings ((load-word 0))
          :unsigned-byte-hyps t :output-vars (next-word)
          :concl (equal next-word buffered)))
       (make-event
        '(def-svtv-to-fsm-thm ,hold-edge
          :svtv-spec-thmname ,hold-algebra :eliminate-override-vars :all :rule-classes nil)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-prove-bank-storage-edge 0)
 (fq468-prove-bank-storage-edge 1)
 (fq468-prove-bank-storage-edge 2)
 (fq468-prove-bank-storage-edge 3))
