(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

; The issued row can use a live tile while another tile has no metadata
; at that row. Observe the three selected scalar operands independently.
(defmacro fq468-define-postscale-selected-tile (tile)
  (let* ((engine "u_machine.u_machine.u_six_layers.u_datapath.u_projection.u_shared_engine.u_engine.")
         (index (str::natstr tile))
         (path (concatenate 'string engine "g_tile[" index "].u_tile."))
         (stem (concatenate 'string "FQ468-POSTSCALE-TILE-" index))
         (view (intern-in-package-of-symbol (concatenate 'string stem "-PORTS") 'fq468))
         (data (intern-in-package-of-symbol (concatenate 'string stem "-DATA") 'fq468))
         (spec (intern-in-package-of-symbol (concatenate 'string stem "-SPEC") 'fq468))
         (algebra (intern-in-package-of-symbol (concatenate 'string stem "-SELECT-ALGEBRA") 'fq468))
         (edge (intern-in-package-of-symbol
                (concatenate 'string "FQ468-G50-POSTSCALE-CAPTURES-TILE-" index "-SCALARS") 'fq468)))
    `(progn
       (defsvtv$ ,view :design *g50-board-design*
         :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
         :stages
         ((:label low :inputs (("core_clk_i" 0))
           :overrides
           ((,(concatenate 'string engine "advance") advance :cond advance-c :output advance-seen)
            (,(concatenate 'string engine "scale_valid_q") valid :cond valid-c :output valid-seen)
            (,(concatenate 'string engine "selected_tile_q") selected :cond selected-c :output selected-seen)
            (,(concatenate 'string engine "row_pipe_q[0]") row :cond row-c :output row-seen)
            (,(concatenate 'string path "dot_o") dot :cond dot-c :output dot-seen)
            (,(concatenate 'string path "multiplier_o") multiplier :cond mul-c :output multiplier-seen)
            (,(concatenate 'string path "exponent_o") exponent-byte :cond exp-c :output exponent-seen)))
          (:label rise :inputs (("core_clk_i" 1)))
          (:label after :inputs (("core_clk_i" 0))
           :outputs ((,(concatenate 'string engine "row_pipe_q[1]") next-row)
                     (,(concatenate 'string engine "low_operand_q") next-low)
                     (,(concatenate 'string engine "high_operand_q") next-high)
                     (,(concatenate 'string engine "scale_operand_q") next-multiplier)
                     (,(concatenate 'string engine "exponent_pipe_q[1]") next-exponent)))))
       (def-svtv-data-export ,data)
       (make-event '(def-svtv-refinement ,view ,data :svtv-spec ,spec
                      :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
       (make-event
        '(def-svtv-generalized-thm ,algebra
           :svtv ,view :svtv-spec ,spec :input-vars () :spec-override-vars ()
           :override-vars (valid row dot multiplier exponent-byte)
           :override-var-bindings ((advance 1) (selected ,tile)) :unsigned-byte-hyps t
           :output-vars (next-row next-low next-high next-multiplier next-exponent)
           :hyp (logbitp 0 valid)
           :concl (and (equal next-row row)
                        (equal next-low (loghead 25 dot))
                        (equal next-high (loghead 27 (logext 10 (logtail 25 dot))))
                        (equal next-multiplier multiplier)
                        (equal next-exponent exponent-byte))))
       (make-event '(def-svtv-to-fsm-thm ,edge :svtv-spec-thmname ,algebra
                      :eliminate-override-vars :all :rule-classes nil)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-define-postscale-selected-tile 0)
 (fq468-define-postscale-selected-tile 1)
 (fq468-define-postscale-selected-tile 2)
 (fq468-define-postscale-selected-tile 3))
