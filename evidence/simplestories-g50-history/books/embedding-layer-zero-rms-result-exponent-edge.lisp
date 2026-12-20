(in-package "SV")

(include-book "embedding-layer-zero-ingress-exponent-latches" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(fq468-define-ingress-exponent-latch
 fq468-rms-result-exponent-latch fq468-rms-result-exponent-latch-data
 "u_machine.u_machine.u_six_layers.u_datapath." "rms_exponent_q"
 (("engine_state_q" phase phase-test phase-seen)
  ("fault_q" fault fault-test fault-seen)
  ("child_fault" child-fault child-test child-seen)
  ("upstream_fault_i" upstream upstream-test upstream-seen)
  ("rms_result_valid" valid valid-test valid-seen)
  ("rms_result_index" row row-test row-seen)
  ("rms_result_last" last last-test last-seen)
  ("output_index_q" output-index index-test index-seen)
  ("rms_result_exponent" exponent exponent-test exponent-seen)))

(defsvtv$ fq468-rms-result-exponent-wire :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_machine.u_six_layers.u_datapath.u_rmsnorm.u_frozen_vector_normalizer.result_exponent_o"
     normalized :cond norm-test :output normalized-seen))
   :outputs
   (("u_machine.u_machine.u_six_layers.u_datapath.rms_result_exponent" delivered)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-refinement fq468-rms-result-exponent-latch fq468-rms-result-exponent-latch-data
     :svtv-spec fq468-rms-result-exponent-latch-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (fq468-prove-ingress-exponent-latch
  fq468-rms-result-exponent-latch fq468-rms-result-exponent-latch-spec
  fq468-g50-ordered-rms-result-latches-its-exponent fq468-rms-result-exponent-capture-algebra
  (row last output-index exponent)
  ((lock 1) (rise-lock 1) (phase 1) (fault 0) (child-fault 0) (upstream 0) (valid 1))
  (and (unsigned-byte-p 8 output-index) (equal row output-index)
       (equal last (if (equal row 255) 1 0)))
  exponent)
 (fq468-prove-ingress-exponent-latch
  fq468-rms-result-exponent-latch fq468-rms-result-exponent-latch-spec
  fq468-g50-non-rms-clocks-hold-the-completed-exponent fq468-rms-result-exponent-retention-algebra
  (phase stored)
  ()
  (not (equal phase 1)) stored)
 (def-svtv-data-export fq468-rms-result-exponent-wire-data)
 (make-event
  '(def-svtv-refinement fq468-rms-result-exponent-wire fq468-rms-result-exponent-wire-data
     :svtv-spec fq468-rms-result-exponent-wire-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-rms-result-exponent-wire-algebra
     :svtv fq468-rms-result-exponent-wire :svtv-spec fq468-rms-result-exponent-wire-spec
     :input-vars () :spec-override-vars () :override-vars (normalized)
     :unsigned-byte-hyps t :output-vars (delivered)
     :concl (equal delivered normalized)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-normalizer-exponent-wire-reaches-the-datapath
     :svtv-spec-thmname fq468-rms-result-exponent-wire-algebra
     :eliminate-override-vars :all :rule-classes nil)))
