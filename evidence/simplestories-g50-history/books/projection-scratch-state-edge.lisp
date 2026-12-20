(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-projection-scratch-state ()
  (let ((p "u_machine.u_machine.u_six_layers.u_datapath."))
    `(defsvtv$ fq468-projection-scratch-state :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string p "rst_n") reset :cond reset-c :output reset-seen)
          (,(concatenate 'string p "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string p "fault_q") fault :cond fault-c :output fault-seen)
          (,(concatenate 'string p "engine_state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string p "current_stage_q") stage :cond stage-c :output stage-seen)
          (,(concatenate 'string p "output_index_q") cursor :cond cursor-c :output cursor-seen)
          (,(concatenate 'string p "projection_result_count") count :cond count-c :output count-seen)
          (,(concatenate 'string p "query_exponent_q") q-exp :cond qe-c :output q-exp-seen)
          (,(concatenate 'string p "key_exponent_q") k-exp :cond ke-c :output k-exp-seen)
          (,(concatenate 'string p "value_exponent_q") v-exp :cond ve-c :output v-exp-seen)
          (,(concatenate 'string p "norm_result_valid") valid :cond valid-c :output valid-seen)
          (,(concatenate 'string p "norm_result_ready") ready :cond ready-c :output ready-seen)
          (,(concatenate 'string p "norm_result_fire") fire :cond fire-c :output fire-seen)
          (,(concatenate 'string p "norm_result_index") row :cond row-c :output row-seen)
          (,(concatenate 'string p "norm_result_last") last-row :cond last-c :output last-seen)
          (,(concatenate 'string p "norm_result_exponent") exp :cond exp-c :output exp-seen)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides
         ((,(concatenate 'string p "rst_n") rise-reset :cond rise-reset-c :output rise-reset-seen)
          (,(concatenate 'string p "clear_i") rise-clear :cond rise-clear-c :output rise-clear-seen)
          (,(concatenate 'string p "projection_result_count") rise-count :cond rise-count-c :output rise-count-seen)
          (,(concatenate 'string p "norm_result_valid") rise-valid :cond rise-valid-c :output rise-valid-seen)
          (,(concatenate 'string p "norm_result_ready") rise-ready :cond rise-ready-c :output rise-ready-seen)
          (,(concatenate 'string p "norm_result_fire") rise-fire :cond rise-fire-c :output rise-fire-seen)
          (,(concatenate 'string p "norm_result_index") rise-row :cond rise-row-c :output rise-row-seen)
          (,(concatenate 'string p "norm_result_last") rise-last :cond rise-last-c :output rise-last-seen)
          (,(concatenate 'string p "norm_result_exponent") rise-exp :cond rise-exp-c :output rise-exp-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,(concatenate 'string p "rst_n") after-reset :cond after-reset-c :output after-reset-seen))
         :outputs
         ((,(concatenate 'string p "output_index_q") next-cursor)
          (,(concatenate 'string p "query_exponent_q") next-q-exp)
          (,(concatenate 'string p "key_exponent_q") next-k-exp)
          (,(concatenate 'string p "value_exponent_q") next-v-exp)))))))

(fq468-define-projection-scratch-state)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-projection-scratch-state-data)
 (make-event '(def-svtv-refinement fq468-projection-scratch-state fq468-projection-scratch-state-data
               :svtv-spec fq468-projection-scratch-state-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-scratch-cursor-and-exponents-algebra
     :svtv fq468-projection-scratch-state :svtv-spec fq468-projection-scratch-state-spec
     :input-vars () :spec-override-vars ()
     :override-vars (stage cursor q-exp k-exp v-exp valid ready fire row last-row exp)
     :override-var-bindings ((phase 2) (reset 1) (rise-reset 1) (after-reset 1) (clear 0) (rise-clear 0) (fault 0)
                             (count (if (equal stage 1) 256 128)) (rise-count (if (equal stage 1) 256 128))
                             (rise-valid valid) (rise-ready ready) (rise-fire fire)
                             (rise-row row) (rise-last last-row) (rise-exp exp))
     :unsigned-byte-hyps t
     :output-vars (next-cursor next-q-exp next-k-exp next-v-exp)
     :hyp (and (member-equal stage '(1 2 3))
               (< cursor (if (equal stage 1) 256 128))
               (equal fire (if (and (equal valid 1) (equal ready 1)) 1 0))
               (implies (equal fire 1)
                        (and (equal row cursor)
                             (equal last-row (if (equal cursor (if (equal stage 1) 255 127)) 1 0)))))
     :concl (let ((accepted (equal fire 1)))
              (and (equal next-cursor (if (and accepted (equal last-row 0)) (loghead 10 (+ 1 cursor)) cursor))
                   (equal next-q-exp (if (and accepted (equal stage 1)) exp q-exp))
                   (equal next-k-exp (if (and accepted (equal stage 2)) exp k-exp))
                   (equal next-v-exp (if (and accepted (equal stage 3)) exp v-exp))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-qkv-accepted-result-updates-the-scratch-cursor-and-exponent
     :svtv-spec-thmname fq468-projection-scratch-cursor-and-exponents-algebra
     :eliminate-override-vars :all :rule-classes nil)))
