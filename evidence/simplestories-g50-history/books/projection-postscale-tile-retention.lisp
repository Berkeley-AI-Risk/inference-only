(in-package "SV")

(include-book "projection-issued-postscale" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defund fq468-g50-projection-selected-postscale-operands (tile k outs)
  (let ((view (fq468-g50-projection-selected-postscale-view tile)))
    (list (fq468-projection-tile-pin 'dot-seen view k outs)
          (fq468-projection-tile-pin 'exponent-seen view k outs)
          (fq468-projection-tile-pin 'multiplier-seen view k outs))))

(defund fq468-projection-postscale-operands-defined-p (operands)
  (and (unsigned-byte-p 35 (car operands))
       (unsigned-byte-p 8 (cadr operands))
       (unsigned-byte-p 16 (caddr operands))))

(defmacro fq468-define-projection-tile-retention (tile)
  (let* ((index (str::natstr tile))
         (path (concatenate 'string
                 "u_machine.u_machine.u_six_layers.u_datapath.u_projection.u_shared_engine.u_engine.g_tile["
                 index "].u_tile."))
         (stem (concatenate 'string "FQ468-G50-POSTSCALE-TILE-" index "-RETENTION-"))
         (view (intern-in-package-of-symbol (concatenate 'string stem "PORTS") 'fq468))
         (map (intern-in-package-of-symbol (concatenate 'string stem "PORTS-FSM-OUTPUT-MAP") 'fq468))
         (constraints (intern-in-package-of-symbol (concatenate 'string stem "PORTS-FSM-CONSTRAINTS") 'fq468))
         (data (intern-in-package-of-symbol (concatenate 'string stem "DATA") 'fq468))
         (spec (intern-in-package-of-symbol (concatenate 'string stem "SPEC") 'fq468))
         (algebra (intern-in-package-of-symbol (concatenate 'string stem "ALGEBRA") 'fq468))
         (edge (intern-in-package-of-symbol (concatenate 'string stem "EDGE") 'fq468))
         (alias (intern-in-package-of-symbol (concatenate 'string stem "PROBE-ALIASES") 'fq468))
         (clock (intern-in-package-of-symbol (concatenate 'string stem "ONE-CLOCK") 'fq468)))
    `(progn
       (defsvtv$ ,view :design *g50-board-design*
         :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
         :stages
         ((:label low :inputs (("core_clk_i" 0))
           :overrides
           ((,(concatenate 'string path "read_i") read-enable :cond read-c :output read-seen)
            (,(concatenate 'string path "dot_o") dot :cond dot-c :output dot-seen)
            (,(concatenate 'string path "exponent_o") exponent-byte :cond exp-c :output exponent-seen)
            (,(concatenate 'string path "multiplier_o") multiplier :cond mul-c :output multiplier-seen)))
          (:label rise :inputs (("core_clk_i" 1)))
          (:label after :inputs (("core_clk_i" 0))
           :outputs ((,(concatenate 'string path "dot_o") next-dot)
                     (,(concatenate 'string path "exponent_o") next-exponent)
                     (,(concatenate 'string path "multiplier_o") next-multiplier)))))
       (def-svtv-data-export ,data)
       (make-event '(def-svtv-refinement ,view ,data :svtv-spec ,spec
                      :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
       (make-event
        '(def-svtv-generalized-thm ,algebra
           :svtv ,view :svtv-spec ,spec :input-vars () :spec-override-vars ()
           :override-vars (dot exponent-byte multiplier)
           :override-var-bindings ((read-enable 0)) :unsigned-byte-hyps t
           :output-vars (next-dot next-exponent next-multiplier)
           :concl (and (equal next-dot dot) (equal next-exponent exponent-byte)
                        (equal next-multiplier multiplier))))
       (make-event '(def-svtv-to-fsm-thm ,edge :svtv-spec-thmname ,algebra
                      :eliminate-override-vars :all :rule-classes nil))
       (local (defthm ,alias
         (let ((scale (fq468-g50-projection-selected-postscale-view ,tile))
               (retain (,map)))
           (and (equal (cadr (hons-get 'dot-seen scale)) (cadr (hons-get 'dot-seen retain)))
                (equal (cadr (hons-get 'dot-seen scale)) (cadr (hons-get 'next-dot retain)))
                (equal (cadr (hons-get 'exponent-seen scale)) (cadr (hons-get 'exponent-seen retain)))
                (equal (cadr (hons-get 'exponent-seen scale)) (cadr (hons-get 'next-exponent retain)))
                (equal (cadr (hons-get 'multiplier-seen scale)) (cadr (hons-get 'multiplier-seen retain)))
                (equal (cadr (hons-get 'multiplier-seen scale)) (cadr (hons-get 'next-multiplier retain)))))
         :hints (("Goal" :in-theory (enable fq468-g50-projection-selected-postscale-view ,map)))
         :rule-classes nil))
       (defthm ,clock
         (let ((outs (fq468-outputs envs initst)))
           (implies (and (fq468-clock (,constraints) k envs outs)
                         (equal (fq468-projection-tile-pin 'read-seen (,map) k outs) 0)
                         (fq468-projection-postscale-operands-defined-p
                          (fq468-g50-projection-selected-postscale-operands ,tile k outs)))
                    (equal (fq468-g50-projection-selected-postscale-operands ,tile (+ 2 k) outs)
                           (fq468-g50-projection-selected-postscale-operands ,tile k outs))))
         :hints (("Goal"
                  :use (,alias (:instance ,edge (base-cycle k) (base-cycle+2 (+ 2 k))))
                  :in-theory (e/d (fq468-outputs fq468-clock fq468-projection-tile-pin ,map
                                   fq468-g50-projection-selected-postscale-view
                                   fq468-g50-projection-selected-postscale-operands
                                   fq468-projection-postscale-operands-defined-p)
                                  (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take fix
                                   lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
                  :do-not-induct t))
         :rule-classes nil))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-define-projection-tile-retention 0)
 (fq468-define-projection-tile-retention 1)
 (fq468-define-projection-tile-retention 2)
 (fq468-define-projection-tile-retention 3))

(defund fq468-g50-projection-postscale-no-issue-clock (tile k envs outs)
  (and (equal (fq468-projection-tile-pin 'issue-seen (fq468-projection-tile-issue-edge-fsm-output-map)
                                        k outs) 0)
       (case tile
         (0 (fq468-clock (fq468-g50-postscale-tile-0-retention-ports-fsm-constraints) k envs outs))
         (1 (fq468-clock (fq468-g50-postscale-tile-1-retention-ports-fsm-constraints) k envs outs))
         (2 (fq468-clock (fq468-g50-postscale-tile-2-retention-ports-fsm-constraints) k envs outs))
         (3 (fq468-clock (fq468-g50-postscale-tile-3-retention-ports-fsm-constraints) k envs outs))
         (otherwise nil))))

(defthm fq468-g50-projection-no-issue-preserves-the-selected-postscale-operands
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-g50-projection-postscale-no-issue-clock tile k envs outs)
                  (fq468-projection-postscale-operands-defined-p
                   (fq468-g50-projection-selected-postscale-operands tile k outs)))
             (equal (fq468-g50-projection-selected-postscale-operands tile (+ 2 k) outs)
                    (fq468-g50-projection-selected-postscale-operands tile k outs))))
  :hints (("Goal"
           :cases ((equal tile 0) (equal tile 1) (equal tile 2) (equal tile 3))
           :use (fq468-g50-postscale-tile-0-retention-one-clock fq468-g50-postscale-tile-1-retention-one-clock
                 fq468-g50-postscale-tile-2-retention-one-clock fq468-g50-postscale-tile-3-retention-one-clock)
           :in-theory (e/d (fq468-g50-projection-postscale-no-issue-clock fq468-projection-tile-pin
                            fq468-projection-tile-issue-edge-fsm-output-map)
                           (fq468-outputs fq468-clock lhs-eval-zx nth
                            fq468-g50-projection-selected-postscale-operands
                            fq468-projection-postscale-operands-defined-p))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-g50-projection-postscale-no-issue-window (n tile k envs outs)
  (if (zp n) t
    (and (fq468-g50-projection-postscale-no-issue-clock tile k envs outs)
         (fq468-g50-projection-postscale-no-issue-window (1- n) tile (+ 2 k) envs outs))))

(defthm fq468-g50-projection-selected-operands-survive-every-clock-without-an-issue
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp n) (natp k)
                  (fq468-g50-projection-postscale-no-issue-window n tile k envs outs)
                  (fq468-projection-postscale-operands-defined-p
                   (fq468-g50-projection-selected-postscale-operands tile k outs)))
             (equal (fq468-g50-projection-selected-postscale-operands tile (fq468-after-clocks n k) outs)
                    (fq468-g50-projection-selected-postscale-operands tile k outs))))
  :hints (("Goal"
           :induct (fq468-g50-projection-postscale-no-issue-window n tile k envs (fq468-outputs envs initst))
           :in-theory (e/d (fq468-g50-projection-postscale-no-issue-window fq468-after-clocks)
                           (fq468-outputs fq468-g50-projection-postscale-no-issue-clock
                            fq468-g50-projection-selected-postscale-operands
                            fq468-projection-postscale-operands-defined-p))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use fq468-g50-projection-no-issue-preserves-the-selected-postscale-operands))
  :rule-classes nil)
