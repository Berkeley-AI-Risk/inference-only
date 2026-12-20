(in-package "SV")

(include-book "embedding-auth-bank-fill-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "std/strings/decimal" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-prove-bank-post-fill-control (bank)
  (let* ((suffix (str::natstr bank))
         (path (concatenate 'string "u_machine.u_auth.g_bank[" suffix "].u_bank."))
         (view (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-POST-FILL-" suffix) 'fq468))
         (data (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-POST-FILL-DATA-" suffix) 'fq468))
         (spec (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-POST-FILL-SPEC-" suffix) 'fq468))
         (algebra (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-POST-FILL-ALGEBRA-" suffix) 'fq468))
         (edge (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-BANK-POST-FILL-KEEPS-ITS-PAGE-AND-ONLY-PADDING-WRITES-" suffix) 'fq468)))
    `(progn
       (defsvtv$ ,view :design *g50-board-design*
        :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
        :stages
        ((:label low
          :inputs (("core_clk_i" 0) ("reset_n_i" reset :hold t))
          :overrides
          ((,(concatenate 'string path "state_q") phase :cond phase-test :output phase-seen)
           (,(concatenate 'string path "begin_fire") assign-page :cond assign-test :output assign-seen)
           (,(concatenate 'string path "page_o") page :cond page-test :output page-seen)
           (,(concatenate 'string path "valid_words_q") limit :cond limit-test :output limit-seen)
           (,(concatenate 'string path "fill_count_q") count :cond count-test :output count-seen))
          :outputs ((,(concatenate 'string path "memory_write") write-enable)
                    (,(concatenate 'string path "memory_write_data") write-word)))
         (:label rise
          :inputs (("core_clk_i" 1))
          :overrides
          ((,(concatenate 'string path "state_q") rise-phase :cond rise-phase-test :output rise-phase-seen)
           (,(concatenate 'string path "begin_fire") rise-assign :cond rise-assign-test :output rise-assign-seen))
          :outputs ((,(concatenate 'string path "memory_write") rise-write-enable)
                    (,(concatenate 'string path "memory_write_data") rise-write-word)))
         (:label after
          :inputs (("core_clk_i" 0))
          :outputs ((,(concatenate 'string path "page_o") next-page)
                    (,(concatenate 'string path "valid_words_q") next-limit)
                    (,(concatenate 'string path "fill_count_q") next-count)))))
       (def-svtv-data-export ,data)
       (make-event
        '(def-svtv-refinement ,view ,data
          :svtv-spec ,spec :inclusive-overridekeys t
          :fsm g50-candidate-board-fsm))
       (make-event
        '(def-svtv-generalized-thm ,algebra
          :svtv ,view :svtv-spec ,spec
          :input-vars () :input-var-bindings ((reset 1)) :spec-override-vars ()
          :override-vars (phase page limit count)
          :override-var-bindings ((assign-page 0) (rise-assign 0) (rise-phase phase))
          :unsigned-byte-hyps t
          :output-vars (write-enable write-word rise-write-enable rise-write-word next-page next-limit next-count)
          :hyp (and (<= 2 phase) (<= phase 9) (implies (equal phase 2) (< count 128)))
          :concl (let ((pad (if (equal phase 2) 1 0)))
                   (and (equal write-enable pad) (equal rise-write-enable pad)
                        (equal write-word 0) (equal rise-write-word 0)
                        (equal next-page page) (equal next-limit limit)
                        (equal next-count (+ count pad))))))
       (make-event
        '(def-svtv-to-fsm-thm ,edge
          :svtv-spec-thmname ,algebra :eliminate-override-vars :all :rule-classes nil)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-prove-bank-post-fill-control 0)
 (fq468-prove-bank-post-fill-control 1)
 (fq468-prove-bank-post-fill-control 2)
 (fq468-prove-bank-post-fill-control 3))
