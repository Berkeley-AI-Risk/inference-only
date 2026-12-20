(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defun fq468-projection-scale-view-ports (path entries overrides)
  (declare (xargs :mode :program))
  (if (endp entries)
      nil
    (let* ((entry (car entries))
           (net (concatenate 'string path (car entry)))
           (name (cadr entry)))
      (cons (if overrides
                (list net name :cond
                      (intern-in-package-of-symbol (concatenate 'string (symbol-name name) "-C") 'fq468)
                      :output (intern-in-package-of-symbol (concatenate 'string (symbol-name name) "-SEEN") 'fq468))
              (list net name))
            (fq468-projection-scale-view-ports path (cdr entries) overrides)))))

(defmacro fq468-define-projection-postscale-ports ()
  (let* ((engine "u_machine.u_machine.u_six_layers.u_datapath.u_projection.u_shared_engine.u_engine.")
         (reset (concatenate 'string engine "reset_n"))
         (old
          '(("state_q" phase) ("live" live) ("advance" advance) ("issue" issue)
            ("issue_count_q" issue-row) ("valid_lanes_q" lanes) ("scale_valid_q" valid) ("result_ready_i" ready)
            ("clear_i" clear) ("control_error" control-error)
            ("start_fire" start) ("descriptor_ok" descriptor-ok) ("row_base" base)
            ("selected_tile_q" tile) ("row_pipe_q[0]" row-0) ("row_pipe_q[1]" row-1)
            ("row_pipe_q[2]" row-2) ("row_pipe_q[3]" row-3)
            ("exponent_pipe_q[1]" exp-1) ("exponent_pipe_q[2]" exp-2) ("exponent_pipe_q[3]" exp-3)
            ("low_operand_q" low) ("high_operand_q" high) ("scale_operand_q" multiplier)
            ("low_product_q" low-p) ("high_product_q" high-p) ("result_q" raw)
            ("tile_dot" dots) ("tile_multiplier" multipliers) ("tile_exponent" exponents)))
         (next
          '(("scale_valid_q" next-valid) ("selected_tile_q" next-tile)
            ("issue_count_q" next-issue-row) ("state_q" next-phase) ("valid_lanes_q" next-lanes)
            ("row_pipe_q[0]" next-row-0) ("row_pipe_q[1]" next-row-1)
            ("row_pipe_q[2]" next-row-2) ("row_pipe_q[3]" next-row-3)
            ("exponent_pipe_q[1]" next-exp-1) ("exponent_pipe_q[2]" next-exp-2) ("exponent_pipe_q[3]" next-exp-3)
            ("low_operand_q" next-low) ("high_operand_q" next-high) ("scale_operand_q" next-multiplier)
            ("low_product_q" next-low-p) ("high_product_q" next-high-p) ("result_q" next-raw))))
    `(defsvtv$ fq468-projection-postscale-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides ((,reset reset-low :cond reset-low-c :output reset-low-seen)
                     ,@(fq468-projection-scale-view-ports engine old t))
         :outputs ,(fq468-projection-scale-view-ports engine
                     '(("result_valid_o" offered-valid) ("result_row_index_o" offered-row)
                       ("result_scaled_raw_o" offered-raw) ("result_source_exponent_o" offered-exponent)
                       ("result_last_o" offered-last)) nil))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,reset reset-rise :cond reset-rise-c :output reset-rise-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,reset reset-after :cond reset-after-c :output reset-after-seen))
         :outputs ,(fq468-projection-scale-view-ports engine next nil))))))

(fq468-define-projection-postscale-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-projection-postscale-data)
 (make-event
  '(def-svtv-refinement fq468-projection-postscale-ports fq468-projection-postscale-data
     :svtv-spec fq468-projection-postscale-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-postscale-output-algebra
     :svtv fq468-projection-postscale-ports :svtv-spec fq468-projection-postscale-spec
     :input-vars () :spec-override-vars ()
     :override-vars (valid ready phase live base row-3 raw exp-3)
     :unsigned-byte-hyps t :output-vars (advance-seen offered-valid offered-row offered-raw offered-exponent)
     :hyp (< (+ base row-3) 8192)
     :concl (let ((publish (and (equal phase 4) (equal live 1) (logbitp 3 valid))))
              (and (equal advance-seen (if (or (equal ready 1) (not (logbitp 3 valid))) 1 0))
                   (equal offered-valid (if publish 1 0))
                   (implies publish (and (equal offered-row (+ base row-3))
                                         (equal offered-raw raw) (equal offered-exponent exp-3)))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-postscale-shares-one-advance-and-publishes-only-live-stage-three
     :svtv-spec-thmname fq468-projection-postscale-output-algebra :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-postscale-valid-algebra
     :svtv fq468-projection-postscale-ports :svtv-spec fq468-projection-postscale-spec
     :input-vars () :spec-override-vars () :override-vars (valid advance issue clear control-error)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1) (phase 4))
     :unsigned-byte-hyps t :output-vars (next-valid)
     :concl (equal next-valid
                   (cond ((or (equal clear 1) (equal control-error 1)) 0)
                         ((equal advance 1) (loghead 4 (+ (* 2 valid) issue)))
                         (t valid)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-postscale-validity-advances-holds-or-clears
     :svtv-spec-thmname fq468-projection-postscale-valid-algebra :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-postscale-emit-algebra
     :svtv fq468-projection-postscale-ports :svtv-spec fq468-projection-postscale-spec
     :input-vars () :spec-override-vars ()
     :override-vars (valid ready live lanes issue-row row-3 advance)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1) (phase 4)
                             (clear 0) (control-error 0))
     :unsigned-byte-hyps t :output-vars (issue-seen offered-last next-issue-row next-phase next-lanes)
     :hyp (and (< 0 lanes) (<= lanes 64))
     :concl (let* ((issue (and (equal live 1) (equal advance 1) (< issue-row lanes)))
                   (last (equal (+ 1 row-3) lanes))
                   (done (and (equal live 1) (logbitp 3 valid) (equal ready 1) last)))
              (and (equal issue-seen (if issue 1 0))
                   (equal offered-last (if last 1 0))
                   (equal next-issue-row (+ issue-row (if issue 1 0)))
                   (equal next-lanes lanes)
                   (equal next-phase (if done 5 4))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-postscale-emit-counts-issues-and-finishes-on-the-last-handshake
     :svtv-spec-thmname fq468-projection-postscale-emit-algebra :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-postscale-reset-algebra
     :svtv fq468-projection-postscale-ports :svtv-spec fq468-projection-postscale-spec
     :input-vars () :spec-override-vars () :override-vars ()
     :override-var-bindings ((reset-low 0) (reset-rise 0) (reset-after 0))
     :unsigned-byte-hyps t :output-vars (next-valid) :concl (equal next-valid 0)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-postscale-reset-clears-the-four-validity-bits
     :svtv-spec-thmname fq468-projection-postscale-reset-algebra :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-postscale-clear-algebra
     :svtv fq468-projection-postscale-ports :svtv-spec fq468-projection-postscale-spec
     :input-vars () :spec-override-vars () :override-vars ()
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1) (clear 1))
     :unsigned-byte-hyps t :output-vars (live-seen offered-valid offered-raw offered-exponent next-valid)
     :concl (and (equal live-seen 0) (equal offered-valid 0) (equal offered-raw 0)
                 (equal offered-exponent 0) (equal next-valid 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-postscale-clear-suppresses-the-output-and-revokes-all-tags
     :svtv-spec-thmname fq468-projection-postscale-clear-algebra :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-postscale-issue-algebra
     :svtv fq468-projection-postscale-ports :svtv-spec fq468-projection-postscale-spec
     :input-vars () :spec-override-vars () :override-vars (issue-row)
     :override-var-bindings ((advance 1) (issue 1))
     :unsigned-byte-hyps t :output-vars (next-tile next-row-0)
     :concl (and (equal next-tile (loghead 2 (logtail 4 issue-row)))
                 (equal next-row-0 (loghead 6 issue-row)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-postscale-issue-retains-the-selected-tile-and-row
     :svtv-spec-thmname fq468-projection-postscale-issue-algebra :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-postscale-select-algebra
     :svtv fq468-projection-postscale-ports :svtv-spec fq468-projection-postscale-spec
     :input-vars () :spec-override-vars () :override-vars (valid tile row-0 dots multipliers exponents)
     :override-var-bindings ((advance 1))
     :unsigned-byte-hyps t :output-vars (next-row-1 next-low next-high next-multiplier next-exp-1)
     :hyp (logbitp 0 valid)
     :concl (let ((dot (4vec-part-select (* 35 (- 3 tile)) 35 dots)))
              (and (equal next-row-1 row-0)
                   (equal next-low (loghead 25 dot))
                   (equal next-high (loghead 27 (logext 10 (logtail 25 dot))))
                   (equal next-multiplier (4vec-part-select (* 16 (- 3 tile)) 16 multipliers))
                   (equal next-exp-1 (4vec-part-select (* 8 (- 3 tile)) 8 exponents))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-postscale-captures-the-selected-dot-and-metadata
     :svtv-spec-thmname fq468-projection-postscale-select-algebra :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-postscale-multiply-algebra
     :svtv fq468-projection-postscale-ports :svtv-spec fq468-projection-postscale-spec
     :input-vars () :spec-override-vars () :override-vars (valid low high multiplier row-1 exp-1)
     :override-var-bindings ((advance 1))
     :unsigned-byte-hyps t :output-vars (next-low-p next-high-p next-row-2 next-exp-2)
     :hyp (logbitp 1 valid)
     :concl (and (equal next-low-p (loghead 48 (* (logext 27 low) (logext 18 multiplier))))
                 (equal next-high-p (loghead 48 (* (logext 27 high) (logext 18 multiplier))))
                 (equal next-row-2 row-1) (equal next-exp-2 exp-1))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-postscale-registers-both-signed-products-with-their-row
     :svtv-spec-thmname fq468-projection-postscale-multiply-algebra :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-postscale-add-algebra
     :svtv fq468-projection-postscale-ports :svtv-spec fq468-projection-postscale-spec
     :input-vars () :spec-override-vars () :override-vars (valid low-p high-p row-2 exp-2)
     :override-var-bindings ((advance 1))
     :unsigned-byte-hyps t :output-vars (next-raw next-row-3 next-exp-3)
     :hyp (logbitp 2 valid)
     :concl (and (equal next-raw (loghead 50 (+ low-p (* (expt 2 25) (logext 48 high-p)))))
                 (equal next-row-3 row-2) (equal next-exp-3 exp-2))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-postscale-adds-both-products-and-retains-the-exponent
     :svtv-spec-thmname fq468-projection-postscale-add-algebra :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-postscale-output-hold-algebra
     :svtv fq468-projection-postscale-ports :svtv-spec fq468-projection-postscale-spec
     :input-vars () :spec-override-vars () :override-vars (row-3 raw exp-3)
     :override-var-bindings ((advance 0))
     :unsigned-byte-hyps t :output-vars (next-row-3 next-raw next-exp-3)
     :concl (and (equal next-row-3 row-3) (equal next-exp-3 exp-3) (equal next-raw raw))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-postscale-stall-holds-the-registered-result-and-tags
     :svtv-spec-thmname fq468-projection-postscale-output-hold-algebra :eliminate-override-vars :all :rule-classes nil)))
