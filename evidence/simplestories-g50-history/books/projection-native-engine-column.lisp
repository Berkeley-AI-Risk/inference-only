(in-package "SV")

(include-book "projection-native-column-transfer" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-engine-calendar-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))
(local (include-book "arithmetic/top-with-meta" :dir :system))

; Keep the bad-marker branch explicit so the clean cursor proof can obtain
; marker agreement from failure exclusion instead of assuming agreement.
(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-engine-complete-column-algebra
     :svtv fq468-projection-engine-calendar-ports :svtv-spec fq468-projection-engine-calendar-spec
     :input-vars () :spec-override-vars () :override-vars (columns column fire last)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                             (phase 2) (clear 0) (error-seen-value 0))
     :unsigned-byte-hyps t :output-vars (next-column next-columns next-phase tile-first tile-last)
     :hyp (< column columns)
     :concl
     (let* ((terminal (equal (+ 1 column) columns))
            (bad-marker (and (equal fire 1) (not (equal last (if terminal 1 0))))))
       (and (equal tile-first (if (equal column 0) 1 0))
            (equal tile-last (if terminal 1 0))
            (equal next-columns columns)
            (equal next-column (if (and (equal fire 1) (not terminal) (not bad-marker)) (+ 1 column) column))
            (equal next-phase (cond (bad-marker 7) ((and (equal fire 1) terminal) 3) (t 2)))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-engine-advances-drains-or-rejects-the-terminal-marker
     :svtv-spec-thmname fq468-projection-engine-complete-column-algebra
     :eliminate-override-vars :all :rule-classes nil)))

(defund fq468-g50-projection-native-engine-view ()
  (fq468-projection-rename-probes
   '((phase . phase-seen) (column . column-seen) (columns . columns-seen)
     (weight-pause . pause-seen) (weight-fire . fire-seen) (tile-done-vector . done-seen))
   (fq468-projection-engine-calendar-ports-fsm-output-map)))

(defund fq468-projection-native-engine-column-clock (k envs outs)
  (let ((map (fq468-projection-engine-calendar-ports-fsm-output-map)))
    (and (fq468-clock (fq468-projection-engine-calendar-ports-fsm-constraints) k envs outs)
         (equal (fq468-projection-tile-pin 'reset-seen map k outs) 1)
         (equal (fq468-projection-tile-pin 'reset-rise-seen map (+ 1 k) outs) 1)
         (equal (fq468-projection-tile-pin 'reset-after-seen map (+ 2 k) outs) 1)
         (equal (fq468-projection-tile-pin 'phase-seen map k outs) 2)
         (equal (fq468-projection-tile-pin 'clear-seen map k outs) 0)
         (equal (fq468-projection-tile-pin 'error-seen map k outs) 0)
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'fire-seen map k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'last-seen map k outs))
         (unsigned-byte-p 10 (fq468-projection-tile-pin 'column-seen map k outs))
         (unsigned-byte-p 10 (fq468-projection-tile-pin 'columns-seen map k outs))
         (< (fq468-projection-tile-pin 'column-seen map k outs)
            (fq468-projection-tile-pin 'columns-seen map k outs)))))

(defthm fq468-g50-physical-column-counter-and-drain-follow-the-accepted-marker
  (let* ((outs (fq468-outputs envs initst))
         (engine (fq468-g50-projection-native-engine-view))
         (map (fq468-projection-engine-calendar-ports-fsm-output-map))
         (column (fq468-projection-engine-column engine k outs))
         (columns (fq468-projection-tile-pin 'columns engine k outs))
         (phase-next (fq468-projection-engine-phase engine (+ 2 k) outs))
         (fire (fq468-projection-tile-pin 'weight-fire engine k outs))
         (last (fq468-projection-tile-pin 'last-seen map k outs))
         (terminal (equal (+ 1 column) columns)))
    (implies (and (fq468-projection-native-engine-column-clock k envs outs)
                  (not (equal phase-next 7)))
             (and (equal (fq468-projection-tile-pin 'columns engine (+ 2 k) outs) columns)
                  (equal (fq468-projection-engine-column engine (+ 2 k) outs)
                         (if (and (equal fire 1) (not terminal)) (+ 1 column) column))
                  (equal phase-next (if (and (equal fire 1) terminal) 3 2))
                  (implies (equal fire 1) (equal last (if terminal 1 0))))))
  :hints (("Goal"
           :use ((:instance fq468-g50-projection-engine-advances-drains-or-rejects-the-terminal-marker
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-projection-native-engine-column-clock
                            fq468-g50-projection-native-engine-view
                            fq468-projection-engine-column fq468-projection-engine-phase
                            fq468-projection-tile-pin fq468-clock fq468-outputs
                            fq468-projection-engine-calendar-ports-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-projection-native-tag-outputs (tiles engine)
  (if (endp tiles)
      nil
    (let* ((index (str::natstr (car tiles)))
           (path (concatenate 'string engine "g_tile[" index "].u_tile.")))
      (cons (list (concatenate 'string path "first_i")
                  (intern-in-package-of-symbol (concatenate 'string "FIRST-" index) 'fq468))
            (cons (list (concatenate 'string path "last_i")
                        (intern-in-package-of-symbol (concatenate 'string "LAST-" index) 'fq468))
                  (fq468-projection-native-tag-outputs (cdr tiles) engine))))))

(defmacro fq468-define-projection-native-tags ()
  (let ((engine "u_machine.u_machine.u_six_layers.u_datapath.u_projection.u_shared_engine.u_engine."))
    `(defsvtv$ fq468-projection-native-tags :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides ((,(concatenate 'string engine "column_q") column :cond column-c :output column-seen)
                     (,(concatenate 'string engine "columns_q") columns :cond columns-c :output columns-seen))
         :outputs ,(fq468-projection-native-tag-outputs '(0 1 2 3) engine))
        (:label rise :inputs (("core_clk_i" 1)))
        (:label after :inputs (("core_clk_i" 0))
         :outputs ((,(concatenate 'string engine "state_q") next-phase)))))))

(fq468-define-projection-native-tags)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-projection-native-tags-data)
 (make-event
  '(def-svtv-refinement fq468-projection-native-tags fq468-projection-native-tags-data
     :svtv-spec fq468-projection-native-tags-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-native-tags-algebra
     :svtv fq468-projection-native-tags :svtv-spec fq468-projection-native-tags-spec
     :input-vars () :spec-override-vars () :override-vars (columns column)
     :unsigned-byte-hyps t :output-vars (first-0 last-0 first-1 last-1 first-2 last-2 first-3 last-3)
     :hyp (< column columns)
     :concl (let ((first (if (equal column 0) 1 0))
                  (last (if (equal (+ 1 column) columns) 1 0)))
              (and (equal first-0 first) (equal first-1 first) (equal first-2 first) (equal first-3 first)
                   (equal last-0 last) (equal last-1 last) (equal last-2 last) (equal last-3 last)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-engine-broadcasts-first-and-last-to-all-tiles
     :svtv-spec-thmname fq468-projection-native-tags-algebra :eliminate-override-vars :all :rule-classes nil)))

(local (defthm fq468-projection-native-tag-clock-shares-engine-samples
  (and (equal (fq468-projection-native-tags-fsm-constraints)
              (fq468-projection-engine-calendar-ports-fsm-constraints))
       (let ((tags (fq468-projection-native-tags-fsm-output-map))
             (engine (fq468-projection-engine-calendar-ports-fsm-output-map)))
         (and (equal (cadr (hons-get 'column-seen tags)) (cadr (hons-get 'column-seen engine)))
              (equal (cadr (hons-get 'columns-seen tags)) (cadr (hons-get 'columns-seen engine))))))
  :hints (("Goal" :in-theory (enable fq468-projection-native-tags-fsm-constraints
                                    fq468-projection-engine-calendar-ports-fsm-constraints
                                    fq468-projection-native-tags-fsm-output-map
                                    fq468-projection-engine-calendar-ports-fsm-output-map)))
  :rule-classes nil))

(defmacro fq468-prove-native-engine-column-tags (tile)
  (let* ((prefix (concatenate 'string "FQ468-G50-PROJECTION-TILE-" (str::natstr tile) "-"))
         (contacts (intern-in-package-of-symbol (concatenate 'string prefix "CONTACTS-FSM-OUTPUT-MAP") 'fq468))
         (tag-aliases (intern-in-package-of-symbol (concatenate 'string prefix "USES-ENGINE-COLUMN-TAG-WIRES") 'fq468))
         (first (intern-in-package-of-symbol (concatenate 'string "FIRST-" (str::natstr tile)) 'fq468))
         (last (intern-in-package-of-symbol (concatenate 'string "LAST-" (str::natstr tile)) 'fq468))
         (tags (intern-in-package-of-symbol (concatenate 'string prefix "COLUMN-TAGS-FOLLOW-THE-PHYSICAL-ENGINE-CURSOR") 'fq468)))
    `(progn
       (local (defthm ,tag-aliases
         (let ((contacts (,contacts))
               (tags (fq468-projection-native-tags-fsm-output-map)))
           (and (equal (cadr (hons-get 'first-seen contacts)) (cadr (hons-get ',first tags)))
                (equal (cadr (hons-get 'last-seen contacts)) (cadr (hons-get ',last tags)))))
         :hints (("Goal" :in-theory (enable ,contacts fq468-projection-native-tags-fsm-output-map)))
         :rule-classes nil))
       (defthm ,tags
         (let* ((outs (fq468-outputs envs initst))
                (engine (fq468-g50-projection-native-engine-view))
                (column (fq468-projection-engine-column engine k outs))
                (columns (fq468-projection-tile-pin 'columns engine k outs)))
           (implies (fq468-projection-native-engine-column-clock k envs outs)
                    (and (equal (fq468-projection-tile-pin 'first-seen (,contacts) k outs)
                                (if (equal column 0) 1 0))
                         (equal (fq468-projection-tile-pin 'last-seen (,contacts) k outs)
                                (if (equal (+ 1 column) columns) 1 0)))))
         :hints (("Goal"
                  :use (,tag-aliases fq468-projection-native-tag-clock-shares-engine-samples
                        (:instance fq468-g50-projection-engine-broadcasts-first-and-last-to-all-tiles
                                   (base-cycle k)))
                  :in-theory (e/d (fq468-projection-native-engine-column-clock
                                   fq468-g50-projection-native-engine-view fq468-projection-engine-column
                                   fq468-projection-tile-pin fq468-clock fq468-outputs
                                   fq468-projection-engine-calendar-ports-fsm-output-map)
                                  (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                                   svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))
                  :do-not-induct t))
         :rule-classes nil))))

(fq468-prove-native-engine-column-tags 0)
(fq468-prove-native-engine-column-tags 1)
(fq468-prove-native-engine-column-tags 2)
(fq468-prove-native-engine-column-tags 3)
