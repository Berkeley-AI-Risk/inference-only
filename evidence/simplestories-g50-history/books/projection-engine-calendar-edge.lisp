(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-projection-engine-calendar ()
  (let* ((engine "u_machine.u_machine.u_six_layers.u_datapath.u_projection.u_shared_engine.u_engine.")
         (rst (concatenate 'string engine "reset_n")))
    `(defsvtv$ fq468-projection-engine-calendar-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,rst reset-low :cond reset-low-c :output reset-seen)
          (,(concatenate 'string engine "state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string engine "weight_pause_q") pause :cond pause-c :output pause-seen)
          (,(concatenate 'string engine "kill") kill :cond kill-c :output kill-seen)
          (,(concatenate 'string engine "start_fire") start :cond start-c :output start-seen)
          (,(concatenate 'string engine "weight_fire") fire :cond fire-c :output fire-seen)
          (,(concatenate 'string engine "weight_valid_i") valid :cond valid-c :output valid-seen)
          (,(concatenate 'string engine "weight_last_i") last :cond last-c :output last-seen)
          (,(concatenate 'string engine "columns_q") columns :cond columns-c :output columns-seen)
          (,(concatenate 'string engine "column_q") column :cond column-c :output column-seen)
          (,(concatenate 'string engine "descriptor_ok") desc-ok :cond desc-ok-c :output desc-ok-seen)
          (,(concatenate 'string engine "descriptor_columns") desc-columns :cond desc-cols-c :output desc-cols-seen)
          (,(concatenate 'string engine "metadata_fire") meta-fire :cond mf-c :output mf-seen)
          (,(concatenate 'string engine "metadata_error") meta-error :cond me-c :output me-seen)
          (,(concatenate 'string engine "metadata_count_q") meta-count :cond mc-c :output mc-seen)
          (,(concatenate 'string engine "tile_done") done :cond done-c :output done-seen)
          (,(concatenate 'string engine "live") live :cond live-c :output live-seen)
          (,(concatenate 'string engine "advance") advance :cond advance-c :output advance-seen)
          (,(concatenate 'string engine "issue_count_q") issue-count :cond count-c :output issue-count-seen)
          (,(concatenate 'string engine "valid_lanes_q") lanes :cond lanes-c :output lanes-seen)
          (,(concatenate 'string engine "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string engine "control_error") error-seen-value :cond error-c :output error-seen))
         :outputs
         ((,(concatenate 'string engine "g_tile[0].u_tile.done_o") done-0-seen)
          (,(concatenate 'string engine "g_tile[1].u_tile.done_o") done-1-seen)
          (,(concatenate 'string engine "g_tile[2].u_tile.done_o") done-2-seen)
          (,(concatenate 'string engine "g_tile[3].u_tile.done_o") done-3-seen)
          (,(concatenate 'string engine "g_tile[0].u_tile.accept_i") accept-0)
          (,(concatenate 'string engine "g_tile[1].u_tile.accept_i") accept-1)
          (,(concatenate 'string engine "g_tile[2].u_tile.accept_i") accept-2)
          (,(concatenate 'string engine "g_tile[3].u_tile.accept_i") accept-3)
          (,(concatenate 'string engine "g_tile[0].u_tile.read_i") read-0)
          (,(concatenate 'string engine "g_tile[1].u_tile.read_i") read-1)
          (,(concatenate 'string engine "g_tile[2].u_tile.read_i") read-2)
          (,(concatenate 'string engine "g_tile[3].u_tile.read_i") read-3)
          (,(concatenate 'string engine "g_tile[0].u_tile.kill_i") kill-0)
          (,(concatenate 'string engine "g_tile[1].u_tile.kill_i") kill-1)
          (,(concatenate 'string engine "g_tile[2].u_tile.kill_i") kill-2)
          (,(concatenate 'string engine "g_tile[3].u_tile.kill_i") kill-3)
          (,(concatenate 'string engine "g_tile[0].u_tile.begin_i") begin-0)
          (,(concatenate 'string engine "g_tile[1].u_tile.begin_i") begin-1)
          (,(concatenate 'string engine "g_tile[2].u_tile.begin_i") begin-2)
          (,(concatenate 'string engine "g_tile[3].u_tile.begin_i") begin-3)
          (,(concatenate 'string engine "g_tile[0].u_tile.first_i") tile-first)
          (,(concatenate 'string engine "g_tile[0].u_tile.last_i") tile-last)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,rst reset-rise :cond reset-rise-c :output reset-rise-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,rst reset-after :cond reset-after-c :output reset-after-seen))
         :outputs ((,(concatenate 'string engine "weight_pause_q") next-pause)
                   (,(concatenate 'string engine "columns_q") next-columns)
                   (,(concatenate 'string engine "column_q") next-column)
                   (,(concatenate 'string engine "state_q") next-phase)))))))

(fq468-define-projection-engine-calendar)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-projection-engine-calendar-data)
 (make-event
  '(def-svtv-refinement fq468-projection-engine-calendar-ports fq468-projection-engine-calendar-data
     :svtv-spec fq468-projection-engine-calendar-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-engine-gates-algebra
     :svtv fq468-projection-engine-calendar-ports :svtv-spec fq468-projection-engine-calendar-spec
     :input-vars () :spec-override-vars ()
     :override-vars (phase pause valid live advance lanes issue-count)
     :unsigned-byte-hyps t :output-vars (fire-seen accept-0 accept-1 accept-2 accept-3 read-0 read-1 read-2 read-3)
     :concl (and (equal fire-seen (if (and (equal phase 2) (equal pause 0) (equal live 1) (equal valid 1)) 1 0))
                 (equal accept-0 fire-seen) (equal accept-1 fire-seen)
                 (equal accept-2 fire-seen) (equal accept-3 fire-seen)
                 (equal read-0 (if (and (equal phase 4) (< issue-count lanes)
                                       (equal advance 1) (equal live 1)) 1 0))
                 (equal read-1 read-0) (equal read-2 read-0) (equal read-3 read-0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-engine-gates-all-tile-admissions-and-reads
     :svtv-spec-thmname fq468-projection-engine-gates-algebra :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-engine-tile-begin-algebra
     :svtv fq468-projection-engine-calendar-ports :svtv-spec fq468-projection-engine-calendar-spec
     :input-vars () :spec-override-vars () :override-vars (start desc-ok)
     :unsigned-byte-hyps t :output-vars (begin-0 begin-1 begin-2 begin-3)
     :concl (let ((begin (if (and (equal start 1) (equal desc-ok 1)) 1 0)))
              (and (equal begin-0 begin) (equal begin-1 begin)
                   (equal begin-2 begin) (equal begin-3 begin)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-engine-starts-tiles-with-an-accepted-legal-descriptor
     :svtv-spec-thmname fq468-projection-engine-tile-begin-algebra :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-engine-pause-algebra
     :svtv fq468-projection-engine-calendar-ports :svtv-spec fq468-projection-engine-calendar-spec
     :input-vars () :spec-override-vars () :override-vars (pause kill start fire)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1))
     :unsigned-byte-hyps t :output-vars (next-pause)
     :concl (equal next-pause
                   (cond ((or (equal kill 1) (equal start 1)) 0)
                         ((equal fire 1) 15)
                         ((equal pause 0) 0)
                         (t (1- pause))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-engine-advances-the-physical-pause
     :svtv-spec-thmname fq468-projection-engine-pause-algebra :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-engine-column-algebra
     :svtv fq468-projection-engine-calendar-ports :svtv-spec fq468-projection-engine-calendar-spec
     :input-vars () :spec-override-vars () :override-vars (columns column fire last)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                             (phase 2) (clear 0) (error-seen-value 0))
     :unsigned-byte-hyps t :output-vars (next-column next-columns next-phase tile-first tile-last)
     :hyp (and (< column columns)
               (implies (equal fire 1) (equal last (if (equal (+ 1 column) columns) 1 0))))
     :concl (and (equal tile-first (if (equal column 0) 1 0))
                 (equal tile-last (if (equal (+ 1 column) columns) 1 0))
                 (equal next-columns columns)
                 (equal next-column (if (and (equal fire 1) (< (+ 1 column) columns)) (+ 1 column) column))
                 (equal next-phase (if (and (equal fire 1) (equal (+ 1 column) columns)) 3 2)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-engine-column-and-flags-follow-its-accepted-beats
     :svtv-spec-thmname fq468-projection-engine-column-algebra :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-engine-start-column-algebra
     :svtv fq468-projection-engine-calendar-ports :svtv-spec fq468-projection-engine-calendar-spec
     :input-vars () :spec-override-vars () :override-vars (desc-columns)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                             (phase 0) (start 1) (desc-ok 1) (clear 0)
                             (error-seen-value 0))
     :unsigned-byte-hyps t :output-vars (next-column next-columns next-phase)
     :concl (and (equal next-column 0) (equal next-columns desc-columns) (equal next-phase 1))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-engine-descriptor-start-initializes-column-zero
     :svtv-spec-thmname fq468-projection-engine-start-column-algebra :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-engine-meta-column-algebra
     :svtv fq468-projection-engine-calendar-ports :svtv-spec fq468-projection-engine-calendar-spec
     :input-vars () :spec-override-vars () :override-vars (columns column meta-fire lanes meta-count)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                             (phase 1) (meta-error 0) (clear 0)
                             (error-seen-value 0))
     :unsigned-byte-hyps t :output-vars (next-column next-columns next-phase)
     :hyp (< 0 lanes)
     :concl (and (equal next-column column) (equal next-columns columns)
                 (equal next-phase (if (and (equal meta-fire 1) (equal (+ 1 meta-count) lanes)) 2 1)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-engine-final-metadata-opens-weights-with-the-saved-column
     :svtv-spec-thmname fq468-projection-engine-meta-column-algebra :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-engine-last-weight-algebra
     :svtv fq468-projection-engine-calendar-ports :svtv-spec fq468-projection-engine-calendar-spec
     :input-vars () :spec-override-vars () :override-vars (columns column)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                             (phase 2) (fire 1) (last 1) (clear 0)
                             (error-seen-value 0))
     :unsigned-byte-hyps t :output-vars (next-phase tile-last)
     :hyp (and (< 0 columns) (equal column (1- columns)))
     :concl (and (equal tile-last 1) (equal next-phase 3))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-engine-accepting-the-final-weight-enters-drain
     :svtv-spec-thmname fq468-projection-engine-last-weight-algebra :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-projection-engine-drain-algebra
     :svtv fq468-projection-engine-calendar-ports :svtv-spec fq468-projection-engine-calendar-spec
     :input-vars () :spec-override-vars () :override-vars (done)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                             (phase 3) (clear 0) (error-seen-value 0))
     :unsigned-byte-hyps t :output-vars (next-phase)
     :concl (equal next-phase (if (equal done 15) 4 3))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-engine-drain-waits-for-all-tile-done-pins
     :svtv-spec-thmname fq468-projection-engine-drain-algebra :eliminate-override-vars :all :rule-classes nil)))

(defthm fq468-g50-projection-engine-done-vector-is-the-four-tile-pulses
  (let* ((view (fq468-projection-engine-calendar-ports-fsm-output-map))
         (done (cadr (hons-get 'done-seen view))))
    (and (equal (cadr (hons-get 'done-0-seen view)) (lhs-concat 1 done nil))
         (equal (cadr (hons-get 'done-1-seen view)) (lhs-concat 1 (lhs-rsh 1 done) nil))
         (equal (cadr (hons-get 'done-2-seen view)) (lhs-concat 1 (lhs-rsh 2 done) nil))
         (equal (cadr (hons-get 'done-3-seen view)) (lhs-concat 1 (lhs-rsh 3 done) nil))))
  :hints (("Goal" :in-theory (enable fq468-projection-engine-calendar-ports-fsm-output-map)))
  :rule-classes nil)

(defthm fq468-g50-projection-engine-and-tiles-share-the-cancellation-net
  (let* ((view (fq468-projection-engine-calendar-ports-fsm-output-map))
         (kill (cadr (hons-get 'kill-seen view))))
    (and (equal (cadr (hons-get 'kill-0 view)) kill)
         (equal (cadr (hons-get 'kill-1 view)) kill)
         (equal (cadr (hons-get 'kill-2 view)) kill)
         (equal (cadr (hons-get 'kill-3 view)) kill)))
  :hints (("Goal" :in-theory (enable fq468-projection-engine-calendar-ports-fsm-output-map)))
  :rule-classes nil)
