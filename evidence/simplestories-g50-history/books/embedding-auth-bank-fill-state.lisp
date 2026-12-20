(in-package "SV")

(include-book "embedding-auth-bank-fill-port"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "std/strings/decimal" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-prove-bank-fill-state (bank)
  (let* ((suffix (str::natstr bank))
         (path (concatenate 'string "u_machine.u_auth.g_bank[" suffix "].u_bank."))
         (view (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-FILL-STATE-" suffix) 'fq468))
         (data (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-FILL-STATE-DATA-" suffix) 'fq468))
         (spec (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-FILL-STATE-SPEC-" suffix) 'fq468))
         (allocate (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-ALLOCATE-ALGEBRA-" suffix) 'fq468))
         (advance (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-FILL-ADVANCE-ALGEBRA-" suffix) 'fq468))
         (pad (intern-in-package-of-symbol (concatenate 'string "FQ468-AUTH-BANK-PADDING-ADVANCE-ALGEBRA-" suffix) 'fq468))
         (allocate-edge (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-BANK-ASSIGNMENT-STARTS-EMPTY-FILL-" suffix) 'fq468))
         (advance-edge (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-BANK-FILL-COUNTS-ACCEPTED-WORDS-" suffix) 'fq468))
         (pad-edge (intern-in-package-of-symbol (concatenate 'string "FQ468-G50-BANK-PADDING-COUNTS-TO-128-" suffix) 'fq468)))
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
           (,(concatenate 'string path "begin_page_i") new-page :cond new-page-test :output new-page-seen)
           (,(concatenate 'string path "page_o") page :cond page-test :output page-seen)
           (,(concatenate 'string path "fill_fire") take-word :cond take-test :output take-seen)
           (,(concatenate 'string path "fill_count_q") count :cond count-test :output count-seen)
           (,(concatenate 'string path "valid_words_q") limit :cond limit-test :output limit-seen)))
         (:label rise
          :inputs (("core_clk_i" 1))
          :overrides
          ((,(concatenate 'string path "fault_o") rise-fault :cond rf-test :output rise-fault-seen)
           (,(concatenate 'string path "begin_fire") rise-assign :cond ra-test :output rise-assign-seen)
           (,(concatenate 'string path "fill_fire") rise-take :cond rt-test :output rise-take-seen)))
         (:label after
          :inputs (("core_clk_i" 0))
          :outputs
          ((,(concatenate 'string path "state_q") next-phase)
           (,(concatenate 'string path "page_o") next-page)
           (,(concatenate 'string path "fill_count_q") next-count)
           (,(concatenate 'string path "valid_words_q") next-limit)))))
       (def-svtv-data-export ,data)
       (make-event
        '(def-svtv-refinement ,view ,data
          :svtv-spec ,spec :inclusive-overridekeys t
          :fsm g50-candidate-board-fsm))
       (make-event
        '(def-svtv-generalized-thm ,allocate
          :svtv ,view :svtv-spec ,spec
          :input-vars () :input-var-bindings ((reset 1)) :spec-override-vars ()
          :override-vars (phase new-page)
          :override-var-bindings ((fault 0) (rise-fault 0) (error 0) (assign-page 1) (rise-assign 1))
          :unsigned-byte-hyps t :output-vars (next-phase next-page next-count next-limit)
          :hyp (and (or (equal phase 0) (equal phase 9)) (< new-page 1774))
          :concl (and (equal next-phase 1) (equal next-page new-page) (equal next-count 0)
                       (equal next-limit (if (equal new-page 1773) 118 128)))))
       (make-event
        '(def-svtv-to-fsm-thm ,allocate-edge
          :svtv-spec-thmname ,allocate :eliminate-override-vars :all :rule-classes nil))
       (make-event
        '(def-svtv-generalized-thm ,advance
          :svtv ,view :svtv-spec ,spec
          :input-vars () :input-var-bindings ((reset 1)) :spec-override-vars ()
          :override-vars (page count limit take-word)
          :override-var-bindings ((phase 1) (fault 0) (rise-fault 0) (error 0)
                                  (assign-page 0) (rise-assign 0) (rise-take take-word))
          :unsigned-byte-hyps t :output-vars (next-phase next-page next-count next-limit)
          :hyp (and (< count limit) (<= limit 128))
          :concl (and (equal next-page page) (equal next-limit limit)
                       (equal next-count (+ count take-word))
                       (equal next-phase (if (and (equal take-word 1) (equal (+ 1 count) limit))
                                             (if (equal limit 128) 3 2) 1)))))
       (make-event
        '(def-svtv-to-fsm-thm ,advance-edge
          :svtv-spec-thmname ,advance :eliminate-override-vars :all :rule-classes nil))
       (make-event
        '(def-svtv-generalized-thm ,pad
          :svtv ,view :svtv-spec ,spec
          :input-vars () :input-var-bindings ((reset 1)) :spec-override-vars ()
          :override-vars (page count limit)
          :override-var-bindings ((phase 2) (fault 0) (rise-fault 0) (error 0)
                                  (assign-page 0) (rise-assign 0))
          :unsigned-byte-hyps t :output-vars (next-phase next-page next-count next-limit)
          :hyp (< count 128)
          :concl (and (equal next-page page) (equal next-limit limit)
                       (equal next-count (+ 1 count))
                       (equal next-phase (if (equal count 127) 3 2)))))
       (make-event
        '(def-svtv-to-fsm-thm ,pad-edge
          :svtv-spec-thmname ,pad :eliminate-override-vars :all :rule-classes nil)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-prove-bank-fill-state 0)
 (fq468-prove-bank-fill-state 1)
 (fq468-prove-bank-fill-state 2)
 (fq468-prove-bank-fill-state 3))
