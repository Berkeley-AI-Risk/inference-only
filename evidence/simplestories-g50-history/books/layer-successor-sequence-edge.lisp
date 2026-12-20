(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-successor-sequence-ports ()
  (let ((p "u_machine.u_machine.u_six_layers.u_sequence."))
    `(defsvtv$ fq468-successor-sequence-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string p "rst_n") rst :cond rst-c :output rst-seen)
          (,(concatenate 'string p "protocol_fault") fault :cond fault-c :output fault-seen)
          (,(concatenate 'string p "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string p "state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string p "stage_q") stage :cond stage-c :output stage-seen)
          (,(concatenate 'string p "layer_q") layer :cond layer-c :output layer-seen)
          (,(concatenate 'string p "position_q") position :cond position-c :output position-seen)
          (,(concatenate 'string p "private_stage_done_i") retired :cond retired-c :output retired-seen)
          (,(concatenate 'string p "private_stage_ready_i") ready :cond ready-c :output ready-seen)
          (,(concatenate 'string p "fault_q") sticky :cond sticky-c :output sticky-seen))
         :outputs ((,(concatenate 'string p "private_stage_valid_o") issue-valid)
                   (,(concatenate 'string p "private_stage_o") issue-stage)
                   (,(concatenate 'string p "private_layer_o") issue-layer)
                   (,(concatenate 'string p "private_position_o") issue-position)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,(concatenate 'string p "rst_n") rst-rise :cond rr-c :output rr-seen)
                     (,(concatenate 'string p "clear_i") clear-rise :cond clr-r-c :output clr-r-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,(concatenate 'string p "rst_n") rst-after :cond ra-c :output ra-seen))
         :outputs
         ((,(concatenate 'string p "state_q") next-phase)
          (,(concatenate 'string p "stage_q") next-stage)
          (,(concatenate 'string p "layer_q") next-layer)
          (,(concatenate 'string p "position_q") next-position)))))))

(fq468-define-successor-sequence-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-successor-sequence-data)
 (make-event
  '(def-svtv-refinement fq468-successor-sequence-ports fq468-successor-sequence-data
     :svtv-spec fq468-successor-sequence-spec :inclusive-overridekeys t
     :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-successor-sequence-result-and-commit-algebra
     :svtv fq468-successor-sequence-ports :svtv-spec fq468-successor-sequence-spec
     :input-vars () :spec-override-vars () :override-vars (stage layer position retired)
     :override-var-bindings ((rst 1) (rst-rise 1) (rst-after 1) (fault 0) (sticky 0)
                             (clear 0) (clear-rise 0) (phase 3))
     :unsigned-byte-hyps t
     :output-vars (next-phase next-stage next-layer next-position)
     :hyp (and (< layer 6) (or (equal stage 15) (equal stage 16)))
     :concl (and (equal next-position position)
                 (if (equal retired 0)
                     (and (equal next-phase 3) (equal next-stage stage) (equal next-layer layer))
                   (if (equal layer 5)
                       (and (equal next-stage stage) (equal next-layer layer)
                            (equal next-phase (if (equal stage 15) 6 5)))
                     (and (equal next-phase 2)
                          (equal next-stage (if (equal stage 15) 16 0))
                          (equal next-layer (if (equal stage 15) layer (+ 1 layer)))))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-sequencer-retires-residual-and-commit-at-the-owned-position
     :svtv-spec-thmname fq468-successor-sequence-result-and-commit-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-successor-sequence-stage-offer-algebra
     :svtv fq468-successor-sequence-ports :svtv-spec fq468-successor-sequence-spec
     :input-vars () :spec-override-vars () :override-vars (stage layer position)
     :override-var-bindings ((rst 1) (clear 0) (sticky 0) (phase 2))
     :unsigned-byte-hyps t
     :output-vars (issue-valid issue-stage issue-layer issue-position)
     :concl (and (equal issue-valid 1) (equal issue-stage stage)
                 (equal issue-layer layer) (equal issue-position position))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-successor-sequencer-offers-the-owned-stage-before-ready
     :svtv-spec-thmname fq468-successor-sequence-stage-offer-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-successor-sequence-stage-issue-algebra
     :svtv fq468-successor-sequence-ports :svtv-spec fq468-successor-sequence-spec
     :input-vars () :spec-override-vars () :override-vars (stage layer position ready)
     :override-var-bindings ((rst 1) (rst-rise 1) (rst-after 1) (fault 0) (sticky 0)
                             (clear 0) (clear-rise 0) (phase 2))
     :unsigned-byte-hyps t
     :output-vars (issue-valid next-phase next-stage next-layer next-position)
     :concl (and (equal issue-valid 1) (equal next-phase (if (equal ready 1) 3 2))
                 (equal next-stage stage) (equal next-layer layer) (equal next-position position))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-successor-sequencer-holds-the-issued-stage-until-ready
     :svtv-spec-thmname fq468-successor-sequence-stage-issue-algebra
     :eliminate-override-vars :all :rule-classes nil)))
