(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "centaur/sv/svtv/override-part-selects" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-projection-scratch-memory (instance path rows address-width)
  (let* ((prefix (concatenate 'string "FQ468-PROJECTION-" (symbol-name instance) "-SCRATCH"))
         (view (intern-in-package-of-symbol prefix 'fq468))
         (data (intern-in-package-of-symbol (concatenate 'string prefix "-DATA") 'fq468))
         (spec (intern-in-package-of-symbol (concatenate 'string prefix "-SPEC") 'fq468))
         (write-algebra (intern-in-package-of-symbol (concatenate 'string prefix "-WRITE-ALGEBRA") 'fq468))
         (hold-algebra (intern-in-package-of-symbol (concatenate 'string prefix "-HOLD-ALGEBRA") 'fq468))
         (read-algebra (intern-in-package-of-symbol (concatenate 'string prefix "-READ-ALGEBRA") 'fq468))
         (write-edge (intern-in-package-of-symbol (concatenate 'string prefix "-WRITES-CELL") 'fq468))
         (hold-edge (intern-in-package-of-symbol (concatenate 'string prefix "-HOLDS-CELL") 'fq468))
         (read-edge (intern-in-package-of-symbol (concatenate 'string prefix "-READS-CELL") 'fq468))
         (width (* 16 rows))
         (last (1- rows))
         (ram (concatenate 'string "u_machine.u_machine.u_six_layers.u_datapath." path ".")))
    `(progn
       (defsvtv$ ,view :design *g50-board-design*
        :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
        :stages
        ((:label low
          :inputs (("core_clk_i" 0))
          :overrides
          ((,(concatenate 'string ram "payload_mem") memory :cond memory-c :output memory-seen)
           (,(concatenate 'string ram "private_write_enable_i") write-enable :cond we-c :output write-seen)
           (,(concatenate 'string ram "private_write_address_i") write-row :cond wr-c :output write-row-seen)
           (,(concatenate 'string ram "private_write_data_i") write-word :cond wd-c :output write-word-seen)
           (,(concatenate 'string ram "private_read_enable_i") read-enable :cond re-c :output read-seen)
           (,(concatenate 'string ram "private_read_address_i") read-row :cond rr-c :output read-row-seen)))
         (:label rise
          :inputs (("core_clk_i" 1))
          :overrides
          ((,(concatenate 'string ram "private_write_enable_i") rise-write-enable :cond rwe-c :output rise-write-seen)
           (,(concatenate 'string ram "private_write_address_i") rise-write-row :cond rwr-c :output rise-write-row-seen)
           (,(concatenate 'string ram "private_write_data_i") rise-write-word :cond rwd-c :output rise-write-word-seen)
           (,(concatenate 'string ram "private_read_enable_i") rise-read-enable :cond rre-c :output rise-read-seen)
           (,(concatenate 'string ram "private_read_address_i") rise-read-row :cond rrr-c :output rise-read-row-seen)))
         (:label after
          :inputs (("core_clk_i" 0))
          :outputs
          ((,(concatenate 'string ram "payload_mem") next-memory)
           (,(concatenate 'string ram "private_read_data_o") next-read-word)))))
       (def-svtv-data-export ,data)
       (make-event '(def-svtv-refinement ,view ,data :svtv-spec ,spec :inclusive-overridekeys t
                     :fsm g50-candidate-board-fsm))
       (make-event '(def-svtv-generalized-thm ,write-algebra
          :svtv ,view :svtv-spec ,spec :input-vars () :spec-override-vars () :override-vars (write-row write-word)
          :override-var-bindings ((write-enable 1) (rise-write-enable 1)
                                  (rise-write-row write-row) (rise-write-word write-word))
          :unsigned-byte-hyps t :output-vars (next-memory)
          :output-parts ((4vec-part-select (* 16 (- ,last write-row)) 16 next-memory))
          :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
          :concl (equal (4vec-part-select (* 16 (- ,last write-row)) 16 next-memory) write-word)))
       (make-event '(def-svtv-to-fsm-thm ,write-edge :svtv-spec-thmname ,write-algebra
                     :eliminate-override-vars :all :rule-classes nil))
       (make-event '(def-svtv-generalized-thm ,hold-algebra
          :svtv ,view :svtv-spec ,spec :input-vars () :spec-override-vars () :override-vars (write-enable write-row)
          :override-var-bindings ((memory (4vec hi lo)) (rise-write-enable write-enable) (rise-write-row write-row))
          :lemma-svtv-run-args (:boolvars nil) :unsigned-byte-hyps t :output-vars (next-memory)
          :output-parts ((4vec-part-select (* 16 (- ,last row)) 16 next-memory))
          :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
          :hyp (and (unsigned-byte-p ,address-width row) (unsigned-byte-p ,width hi) (unsigned-byte-p ,width lo)
                    (or (equal write-enable 0) (not (equal row write-row)))
                    (integerp (4vec-part-select (* 16 (- ,last row)) 16 (4vec hi lo))))
          :concl (equal (4vec-part-select (* 16 (- ,last row)) 16 next-memory)
                        (4vec-part-select (* 16 (- ,last row)) 16 (4vec hi lo)))))
       (make-event '(def-svtv-to-fsm-thm ,hold-edge :svtv-spec-thmname ,hold-algebra
                     :eliminate-override-vars :all :rule-classes nil))
       (make-event '(def-svtv-generalized-thm ,read-algebra
          :svtv ,view :svtv-spec ,spec :input-vars () :spec-override-vars () :override-vars (read-row)
          :override-var-bindings ((memory (4vec hi lo)) (read-enable 1) (rise-read-enable 1) (rise-read-row read-row))
          :lemma-svtv-run-args (:boolvars nil) :unsigned-byte-hyps t :output-vars (next-read-word)
          :hyp (and (unsigned-byte-p ,width hi) (unsigned-byte-p ,width lo)
                    (integerp (4vec-part-select (* 16 (- ,last read-row)) 16 (4vec hi lo))))
          :concl (equal next-read-word (4vec-part-select (* 16 (- ,last read-row)) 16 (4vec hi lo)))))
       (make-event '(def-svtv-to-fsm-thm ,read-edge :svtv-spec-thmname ,read-algebra
                     :eliminate-override-vars :all :rule-classes nil)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-define-projection-scratch-memory query "u_query_state" 256 8)
 (fq468-define-projection-scratch-memory key "u_key_state" 128 7)
 (fq468-define-projection-scratch-memory value "u_value_state" 128 7))
