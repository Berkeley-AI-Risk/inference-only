(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defmacro fq468-define-projection-tile-issue-view ()
  (let ((engine "u_machine.u_machine.u_six_layers.u_datapath.u_projection.u_shared_engine.u_engine."))
    `(defsvtv$ fq468-projection-tile-issue-edge :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides ((,(concatenate 'string engine "issue") issue :cond issue-c :output issue-seen))
         :outputs
         ((,(concatenate 'string engine "issue_count_q") ordinal-seen)
          (,(concatenate 'string engine "g_tile[0].u_tile.read_i") read-0)
          (,(concatenate 'string engine "g_tile[1].u_tile.read_i") read-1)
          (,(concatenate 'string engine "g_tile[2].u_tile.read_i") read-2)
          (,(concatenate 'string engine "g_tile[3].u_tile.read_i") read-3)
          (,(concatenate 'string engine "g_tile[0].u_tile.read_lane_i") row-0)
          (,(concatenate 'string engine "g_tile[1].u_tile.read_lane_i") row-1)
          (,(concatenate 'string engine "g_tile[2].u_tile.read_lane_i") row-2)
          (,(concatenate 'string engine "g_tile[3].u_tile.read_lane_i") row-3)))))))

(fq468-define-projection-tile-issue-view)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-projection-tile-issue-data)
 (make-event
  '(def-svtv-refinement fq468-projection-tile-issue-edge fq468-projection-tile-issue-data
     :svtv-spec fq468-projection-tile-issue-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm)))

(defthm fq468-g50-projection-issue-reads-the-ordinal-row-in-all-tiles
  (let* ((view (fq468-projection-tile-issue-edge-fsm-output-map))
         (issue (cadr (hons-get 'issue-seen view)))
         (row (lhs-concat 4 (cadr (hons-get 'ordinal-seen view)) nil)))
    (and (equal (cadr (hons-get 'read-0 view)) issue)
         (equal (cadr (hons-get 'read-1 view)) issue)
         (equal (cadr (hons-get 'read-2 view)) issue)
         (equal (cadr (hons-get 'read-3 view)) issue)
         (equal (cadr (hons-get 'row-0 view)) row)
         (equal (cadr (hons-get 'row-1 view)) row)
         (equal (cadr (hons-get 'row-2 view)) row)
         (equal (cadr (hons-get 'row-3 view)) row)))
  :hints (("Goal" :in-theory (enable fq468-projection-tile-issue-edge-fsm-output-map)))
  :rule-classes nil)
