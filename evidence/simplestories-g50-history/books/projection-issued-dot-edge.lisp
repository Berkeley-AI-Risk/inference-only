(in-package "SV")

(include-book "projection-issued-postscale" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/sv/svtv/override-part-selects" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defund fq468-projection-sampled-accumulator-row (row map k outs)
  (4vec-part-select (* 35 (- 15 row)) 35 (fq468-projection-tile-pin 'bank-seen map k outs)))

(defund fq468-projection-sampled-accumulator-write-p (row map k outs)
  (and (equal (fq468-projection-tile-pin 'write-kill-seen map k outs) 0)
       (equal (fq468-projection-tile-pin 'write-begin-seen map k outs) 0)
       (equal (fq468-projection-tile-pin 'read-seen map k outs) 0)
       (equal (fq468-projection-tile-pin 'product-valid-seen map k outs) 1)
       (equal (fq468-projection-tile-pin 'product-row-seen map k outs) row)))

(local (defthm fq468-projection-dot-bank-reconstructs-the-sampled-rails
  (equal (4vec (4vec->upper (lhs-eval-zx lhs env)) (4vec->lower (lhs-eval-zx lhs env)))
         (lhs-eval-zx lhs env))
  :hints (("Goal" :use ((:instance 4vec-fix-is-4vec-of-fields (x (lhs-eval-zx lhs env))))
           :in-theory (disable 4vec-fix-is-4vec-of-fields)))))

(defmacro fq468-define-projection-issued-dot (tile)
  (let* ((index (str::natstr tile))
         (path (concatenate 'string
                 "u_machine.u_machine.u_six_layers.u_datapath.u_projection.u_shared_engine.u_engine.g_tile["
                 index "].u_tile."))
         (stem (concatenate 'string "FQ468-G50-PROJECTION-DOT-TILE-" index "-"))
         (view (intern-in-package-of-symbol (concatenate 'string stem "PORTS") 'fq468))
         (map (intern-in-package-of-symbol (concatenate 'string stem "PORTS-FSM-OUTPUT-MAP") 'fq468))
         (constraints (intern-in-package-of-symbol (concatenate 'string stem "PORTS-FSM-CONSTRAINTS") 'fq468))
         (data (intern-in-package-of-symbol (concatenate 'string stem "DATA") 'fq468))
         (spec (intern-in-package-of-symbol (concatenate 'string stem "SPEC") 'fq468))
         (algebra (intern-in-package-of-symbol (concatenate 'string stem "READ-ALGEBRA") 'fq468))
         (edge (intern-in-package-of-symbol (concatenate 'string stem "READ-EDGE") 'fq468))
         (hold (intern-in-package-of-symbol (concatenate 'string stem "CELL-HOLD-ALGEBRA") 'fq468))
         (hold-edge (intern-in-package-of-symbol (concatenate 'string stem "CELL-HOLD-EDGE") 'fq468))
         (commit (intern-in-package-of-symbol (concatenate 'string stem "CELL-COMMIT-ALGEBRA") 'fq468))
         (commit-edge (intern-in-package-of-symbol (concatenate 'string stem "CELL-COMMIT-EDGE") 'fq468))
         (alias (intern-in-package-of-symbol (concatenate 'string stem "PROBE-ALIASES") 'fq468))
         (rails (intern-in-package-of-symbol (concatenate 'string stem "BANK-WIDTH") 'fq468))
         (clock (intern-in-package-of-symbol (concatenate 'string stem "REGISTERS-THE-ISSUED-DOT") 'fq468))
         (store (intern-in-package-of-symbol (concatenate 'string stem "UPDATES-THE-WATCHED-ACCUMULATOR") 'fq468))
         (bank `(fq468-projection-tile-pin 'bank-seen (,map) k (fq468-outputs envs initst))))
    `(progn
       (defsvtv$ ,view :design *g50-board-design*
         :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
         :stages
         ((:label low :inputs (("core_clk_i" 0))
           :overrides
           ((,(concatenate 'string path "read_i") read-enable :cond read-c :output read-seen)
            (,(concatenate 'string path "read_lane_i") read-row :cond row-c :output row-seen)
            (,(concatenate 'string path "kill_i") kill :cond kill-c :output write-kill-seen)
            (,(concatenate 'string path "begin_i") begin :cond begin-c :output write-begin-seen)
            (,(concatenate 'string path "product_valid_q") product-valid :cond pv-c :output product-valid-seen)
            (,(concatenate 'string path "product_group_q") product-row :cond pr-c :output product-row-seen)
            (,(concatenate 'string path "product_first_q") product-first :cond pf-c :output product-first-seen)
            (,(concatenate 'string path "product_q[0]") product :cond p-c :output product-seen)
            (,(concatenate 'string path "g_lane[0].accumulator_q") bank :cond bank-c :output bank-seen)))
          (:label rise :inputs (("core_clk_i" 1)))
          (:label after :inputs (("core_clk_i" 0))
           :outputs ((,(concatenate 'string path "dot_o") next-dot)
                     (,(concatenate 'string path "g_lane[0].accumulator_q") next-bank)))))
       (def-svtv-data-export ,data)
       (make-event '(def-svtv-refinement ,view ,data :svtv-spec ,spec
                      :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
       (make-event
        '(def-svtv-generalized-thm ,algebra
           :svtv ,view :svtv-spec ,spec :input-vars () :spec-override-vars ()
           :override-vars (read-row)
           :override-var-bindings ((read-enable 1) (bank (4vec hi lo)))
           :lemma-svtv-run-args (:boolvars nil) :unsigned-byte-hyps t :output-vars (next-dot)
           :hyp (and (unsigned-byte-p 560 hi) (unsigned-byte-p 560 lo)
                     (integerp (4vec-part-select (* 35 (- 15 read-row)) 35 (4vec hi lo))))
           :concl (equal next-dot (4vec-part-select (* 35 (- 15 read-row)) 35 (4vec hi lo)))))
       (make-event '(def-svtv-to-fsm-thm ,edge :svtv-spec-thmname ,algebra
                      :eliminate-override-vars :all :rule-classes nil))
       (make-event
        '(def-svtv-generalized-thm ,hold
           :svtv ,view :svtv-spec ,spec :input-vars () :spec-override-vars ()
           :override-vars (read-enable kill begin product-valid product-row)
           :override-var-bindings ((bank (4vec hi lo)))
           :lemma-svtv-run-args (:boolvars nil) :unsigned-byte-hyps t :output-vars (next-bank)
           :output-parts ((4vec-part-select (* 35 (- 15 watched)) 35 next-bank))
           :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
           :hyp (and (unsigned-byte-p 4 watched) (unsigned-byte-p 560 hi) (unsigned-byte-p 560 lo)
                     (integerp (4vec-part-select (* 35 (- 15 watched)) 35 (4vec hi lo)))
                     (or (equal read-enable 1) (equal kill 1) (equal begin 1)
                         (equal product-valid 0) (not (equal product-row watched))))
           :concl (equal (4vec-part-select (* 35 (- 15 watched)) 35 next-bank)
                         (4vec-part-select (* 35 (- 15 watched)) 35 (4vec hi lo)))))
       (make-event '(def-svtv-to-fsm-thm ,hold-edge :svtv-spec-thmname ,hold
                      :eliminate-override-vars :all :rule-classes nil))
       (make-event
        '(def-svtv-generalized-thm ,commit
           :svtv ,view :svtv-spec ,spec :input-vars () :spec-override-vars ()
           :override-vars (product-row product-first product)
           :override-var-bindings ((read-enable 0) (kill 0) (begin 0) (product-valid 1) (bank (4vec hi lo)))
           :lemma-svtv-run-args (:boolvars nil) :unsigned-byte-hyps t :output-vars (next-bank)
           :output-parts ((4vec-part-select (* 35 (- 15 product-row)) 35 next-bank))
           :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
           :hyp (and (unsigned-byte-p 560 hi) (unsigned-byte-p 560 lo)
                     (implies (equal product-first 0)
                              (integerp (4vec-part-select (* 35 (- 15 product-row)) 35 (4vec hi lo)))))
           :concl (equal (4vec-part-select (* 35 (- 15 product-row)) 35 next-bank)
                         (loghead 35 (+ (logext 26 product)
                                        (if (equal product-first 1) 0
                                          (logext 35 (4vec-part-select (* 35 (- 15 product-row)) 35
                                                                       (4vec hi lo)))))))))
       (make-event '(def-svtv-to-fsm-thm ,commit-edge :svtv-spec-thmname ,commit
                      :eliminate-override-vars :all :rule-classes nil))
       (local (defthm ,alias
         (let ((scale (fq468-g50-projection-selected-postscale-view ,tile))
               (metadata (fq468-g50-projection-metadata-tile-view ,tile))
               (dot (,map)))
           (and (equal (cadr (hons-get 'read-seen dot)) (cadr (hons-get 'read-seen metadata)))
                (equal (cadr (hons-get 'row-seen dot)) (cadr (hons-get 'read-row-seen metadata)))
                (equal (cadr (hons-get 'next-dot dot)) (cadr (hons-get 'dot-seen scale)))
                (equal (cadr (hons-get 'next-bank dot)) (cadr (hons-get 'bank-seen dot)))))
         :hints (("Goal" :in-theory (enable fq468-g50-projection-selected-postscale-view
                                            fq468-g50-projection-metadata-tile-view ,map)))
         :rule-classes nil))
       (local (defthm ,rails
         (let ((bank (fq468-projection-tile-pin 'bank-seen (,map) k outs)))
           (and (unsigned-byte-p 560 (4vec->upper bank)) (unsigned-byte-p 560 (4vec->lower bank))))
         :hints (("Goal" :in-theory (enable fq468-projection-tile-pin lhs-eval-zx
                                           4vec-concat 4vec-zero-ext unsigned-byte-p integer-range-p)))
         :rule-classes nil))
       (defthm ,clock
         (let* ((outs (fq468-outputs envs initst))
                (issue (fq468-projection-tile-issue-edge-fsm-output-map))
                (ordinal (fq468-projection-tile-pin 'ordinal-seen issue k outs))
                (cell (fq468-projection-sampled-accumulator-row (loghead 4 ordinal) (,map) k outs)))
           (implies (and (unsigned-byte-p 6 ordinal) (equal (logtail 4 ordinal) ,tile)
                         (equal (fq468-projection-tile-pin 'issue-seen issue k outs) 1)
                         (fq468-clock (,constraints) k envs outs)
                         (integerp cell))
                    (equal (fq468-projection-tile-pin 'dot-seen
                            (fq468-g50-projection-selected-postscale-view ,tile) (+ 2 k) outs)
                           cell)))
         :hints (("Goal"
                  :use (,alias (:instance ,rails (outs (fq468-outputs envs initst)))
                        (:instance ,edge (base-cycle k) (base-cycle+2 (+ 2 k))
                                   (hi (4vec->upper ,bank)) (lo (4vec->lower ,bank)))
                        (:instance fq468-g50-projection-issued-ordinal-supplies-the-metadata-read-row
                                   (tile ,tile) (outs (fq468-outputs envs initst))))
                  :in-theory (e/d (fq468-outputs fq468-clock fq468-projection-tile-pin
                                   fq468-projection-sampled-accumulator-row
                                   fq468-g50-projection-selected-postscale-view fq468-g50-projection-metadata-tile-view)
                                  (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take fix
                                   4vec 4vec->upper 4vec->lower 4vec-part-select loghead logtail
                                   lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
                  :do-not-induct t))
         :rule-classes nil)
       (defthm ,store
         (let* ((outs (fq468-outputs envs initst))
                (map (,map))
                (old (fq468-projection-sampled-accumulator-row row map k outs))
                (first (fq468-projection-tile-pin 'product-first-seen map k outs))
                (write (fq468-projection-sampled-accumulator-write-p row map k outs)))
           (implies (and (unsigned-byte-p 4 row) (fq468-clock (,constraints) k envs outs)
                         (unsigned-byte-p 1 (fq468-projection-tile-pin 'read-seen map k outs))
                         (unsigned-byte-p 1 (fq468-projection-tile-pin 'write-kill-seen map k outs))
                         (unsigned-byte-p 1 (fq468-projection-tile-pin 'write-begin-seen map k outs))
                         (unsigned-byte-p 1 (fq468-projection-tile-pin 'product-valid-seen map k outs))
                         (unsigned-byte-p 4 (fq468-projection-tile-pin 'product-row-seen map k outs))
                         (if write
                             (and (unsigned-byte-p 1 first)
                                  (unsigned-byte-p 26 (fq468-projection-tile-pin 'product-seen map k outs))
                                  (or (equal first 1) (integerp old)))
                           (integerp old)))
                    (equal (fq468-projection-sampled-accumulator-row row map (+ 2 k) outs)
                           (if write
                               (loghead 35 (+ (logext 26 (fq468-projection-tile-pin 'product-seen map k outs))
                                              (if (equal first 1) 0 (logext 35 old))))
                             old))))
         :hints (("Goal"
                  :use (,alias (:instance ,rails (outs (fq468-outputs envs initst)))
                        (:instance ,hold-edge (base-cycle k) (base-cycle+2 (+ 2 k)) (watched row)
                                   (hi (4vec->upper ,bank)) (lo (4vec->lower ,bank)))
                        (:instance ,commit-edge (base-cycle k) (base-cycle+2 (+ 2 k))
                                   (hi (4vec->upper ,bank)) (lo (4vec->lower ,bank))))
                  :in-theory (e/d (fq468-outputs fq468-clock fq468-projection-tile-pin
                                   fq468-projection-sampled-accumulator-row
                                   fq468-projection-sampled-accumulator-write-p)
                                  (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take fix
                                   4vec 4vec->upper 4vec->lower 4vec-part-select loghead logext
                                   lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
                  :do-not-induct t))
         :rule-classes nil))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-define-projection-issued-dot 0)
 (fq468-define-projection-issued-dot 1)
 (fq468-define-projection-issued-dot 2)
 (fq468-define-projection-issued-dot 3))
