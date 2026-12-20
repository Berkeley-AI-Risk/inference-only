(in-package "SV")

(include-book "projection-metadata-header-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/sv/svtv/override-part-selects" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-projection-tile-metadata (tile)
  (let* ((index (str::natstr tile))
         (path (concatenate 'string
                 "u_machine.u_machine.u_six_layers.u_datapath.u_projection.u_shared_engine.u_engine.g_tile["
                 index "].u_tile."))
         (prefix (concatenate 'string "FQ468-G50-TILE-" index "-METADATA-"))
         (view (intern-in-package-of-symbol (concatenate 'string prefix "PORTS") 'fq468))
         (data (intern-in-package-of-symbol (concatenate 'string prefix "DATA") 'fq468))
         (spec (intern-in-package-of-symbol (concatenate 'string prefix "SPEC") 'fq468))
         (store (intern-in-package-of-symbol (concatenate 'string prefix "STORE-ALGEBRA") 'fq468))
         (hold (intern-in-package-of-symbol (concatenate 'string prefix "HOLD-ALGEBRA") 'fq468))
         (read (intern-in-package-of-symbol (concatenate 'string prefix "READ-ALGEBRA") 'fq468))
         (store-edge (intern-in-package-of-symbol (concatenate 'string prefix "WRITES-THE-SELECTED-ROW") 'fq468))
         (hold-edge (intern-in-package-of-symbol (concatenate 'string prefix "HOLDS-AN-UNSELECTED-ROW") 'fq468))
         (read-edge (intern-in-package-of-symbol (concatenate 'string prefix "READ-SUPPLIES-THE-RESULT-ROW") 'fq468)))
    `(progn
       (defsvtv$ ,view :design *g50-board-design*
         :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
         :stages
         ((:label low :inputs (("core_clk_i" 0))
           :overrides
           ((,(concatenate 'string path "metadata_write_i") write :cond write-c :output write-seen)
            (,(concatenate 'string path "metadata_lane_i") write-row :cond row-c :output write-row-seen)
            (,(concatenate 'string path "metadata_exponent_i") exponent :cond exp-c :output write-exponent)
            (,(concatenate 'string path "metadata_multiplier_i") multiplier :cond mult-c :output write-multiplier)
            (,(concatenate 'string path "exponent_q") ex-bank :cond eb-c :output exponent-bank)
            (,(concatenate 'string path "multiplier_q") mu-bank :cond mb-c :output multiplier-bank)
            (,(concatenate 'string path "read_i") read-enable :cond read-c :output read-seen)
            (,(concatenate 'string path "read_lane_i") read-row :cond rr-c :output read-row-seen)))
          (:label rise :inputs (("core_clk_i" 1)))
          (:label after :inputs (("core_clk_i" 0))
           :outputs
           ((,(concatenate 'string path "exponent_q") next-ex-bank)
            (,(concatenate 'string path "multiplier_q") next-mu-bank)
            (,(concatenate 'string path "exponent_o") result-exponent)
            (,(concatenate 'string path "multiplier_o") result-multiplier)))))
       (def-svtv-data-export ,data)
       (make-event '(def-svtv-refinement ,view ,data :svtv-spec ,spec
                      :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
       (make-event
        '(def-svtv-generalized-thm ,store
          :svtv ,view :svtv-spec ,spec :input-vars () :spec-override-vars ()
          :override-vars (write-row exponent multiplier) :override-var-bindings ((write 1))
          :unsigned-byte-hyps t :output-vars (next-ex-bank next-mu-bank)
          :output-parts ((4vec-part-select (* 8 (- 15 write-row)) 8 next-ex-bank)
                         (4vec-part-select (* 16 (- 15 write-row)) 16 next-mu-bank))
          :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
          :concl (and (equal (4vec-part-select (* 8 (- 15 write-row)) 8 next-ex-bank) exponent)
                       (equal (4vec-part-select (* 16 (- 15 write-row)) 16 next-mu-bank) multiplier))))
       (make-event '(def-svtv-to-fsm-thm ,store-edge :svtv-spec-thmname ,store
                      :eliminate-override-vars :all :rule-classes nil))
       (make-event
        '(def-svtv-generalized-thm ,hold
          :svtv ,view :svtv-spec ,spec :input-vars () :spec-override-vars () :override-vars (write write-row)
          :override-var-bindings ((ex-bank (4vec exp-hi exp-lo)) (mu-bank (4vec mul-hi mul-lo)))
          :lemma-svtv-run-args (:boolvars nil) :unsigned-byte-hyps t :output-vars (next-ex-bank next-mu-bank)
          :output-parts ((4vec-part-select (* 8 (- 15 lane)) 8 next-ex-bank)
                         (4vec-part-select (* 16 (- 15 lane)) 16 next-mu-bank))
          :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
          :hyp (and (unsigned-byte-p 4 lane) (unsigned-byte-p 128 exp-hi) (unsigned-byte-p 128 exp-lo)
                    (unsigned-byte-p 256 mul-hi) (unsigned-byte-p 256 mul-lo)
                    (integerp (4vec-part-select (* 8 (- 15 lane)) 8 (4vec exp-hi exp-lo)))
                    (integerp (4vec-part-select (* 16 (- 15 lane)) 16 (4vec mul-hi mul-lo)))
                    (or (equal write 0) (not (equal write-row lane))))
          :concl (and (equal (4vec-part-select (* 8 (- 15 lane)) 8 next-ex-bank)
                             (4vec-part-select (* 8 (- 15 lane)) 8 (4vec exp-hi exp-lo)))
                       (equal (4vec-part-select (* 16 (- 15 lane)) 16 next-mu-bank)
                             (4vec-part-select (* 16 (- 15 lane)) 16 (4vec mul-hi mul-lo))))))
       (make-event '(def-svtv-to-fsm-thm ,hold-edge :svtv-spec-thmname ,hold
                      :eliminate-override-vars :all :rule-classes nil))
       (make-event
        '(def-svtv-generalized-thm ,read
          :svtv ,view :svtv-spec ,spec :input-vars () :spec-override-vars () :override-vars (read-row)
          :override-var-bindings ((read-enable 1) (ex-bank (4vec exp-hi exp-lo)) (mu-bank (4vec mul-hi mul-lo)))
          :lemma-svtv-run-args (:boolvars nil) :unsigned-byte-hyps t :output-vars (result-exponent result-multiplier)
          :hyp (and (unsigned-byte-p 128 exp-hi) (unsigned-byte-p 128 exp-lo)
                    (unsigned-byte-p 256 mul-hi) (unsigned-byte-p 256 mul-lo)
                    (integerp (4vec-part-select (* 8 (- 15 read-row)) 8 (4vec exp-hi exp-lo)))
                    (integerp (4vec-part-select (* 16 (- 15 read-row)) 16 (4vec mul-hi mul-lo))))
          :concl (and (equal result-exponent (4vec-part-select (* 8 (- 15 read-row)) 8 (4vec exp-hi exp-lo)))
                       (equal result-multiplier (4vec-part-select (* 16 (- 15 read-row)) 16 (4vec mul-hi mul-lo))))))
       (make-event '(def-svtv-to-fsm-thm ,read-edge :svtv-spec-thmname ,read
                      :eliminate-override-vars :all :rule-classes nil)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-define-projection-tile-metadata 0)
 (fq468-define-projection-tile-metadata 1)
 (fq468-define-projection-tile-metadata 2)
 (fq468-define-projection-tile-metadata 3))
