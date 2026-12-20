(in-package "SV")

(include-book "g50-reset-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

; The full array is four-state. Only the selected 16-bit cell needs to be
; defined. SV packs the 682 rows in descending bit order.
(defsvtv$ fq468-memory-edge :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low
   :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_machine.u_six_layers.u_datapath.u_projection.activation_store_read"
     read-enable :cond read-c :output read-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_projection.activation_store_read_address"
     address :cond address-c :output address-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_projection.activation_memory_q"
     memory :cond memory-c :output memory-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_projection.activation_q"
     read-latch :cond latch-c :output latch-seen)))
  (:label rise :inputs (("core_clk_i" 1)))
  (:label after
   :inputs (("core_clk_i" 0))
   :outputs
   (("u_machine.u_machine.u_six_layers.u_datapath.u_projection.activation_q" next-latch)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-memory-data)
 (make-event '(def-svtv-refinement fq468-memory-edge fq468-memory-data
               :svtv-spec fq468-memory-spec :inclusive-overridekeys t
               :fsm g50-candidate-board-fsm))
 (make-event '(def-svtv-generalized-thm fq468-latch-hold-algebra
     :svtv fq468-memory-edge :svtv-spec fq468-memory-spec
     :input-vars () :spec-override-vars () :override-vars (read-enable read-latch)
     :unsigned-byte-hyps t :output-vars (next-latch)
     :hyp (equal read-enable 0)
     :concl (equal next-latch read-latch)))
 (make-event '(def-svtv-to-fsm-thm fq468-g50-disabled-activation-read-holds-the-operand
     :svtv-spec-thmname fq468-latch-hold-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event '(def-svtv-generalized-thm fq468-enabled-read-algebra
     :svtv fq468-memory-edge :svtv-spec fq468-memory-spec
     :input-vars () :spec-override-vars () :override-vars (read-enable address)
     :override-var-bindings ((memory (4vec hi lo))) :lemma-svtv-run-args (:boolvars nil)
     :unsigned-byte-hyps t :output-vars (next-latch)
     :hyp (and (unsigned-byte-p 10912 hi) (unsigned-byte-p 10912 lo)
               (equal read-enable 1) (< address 256)
               (integerp (4vec-part-select (* 16 (- 681 address)) 16 (4vec hi lo))))
     :concl (equal next-latch (4vec-part-select (* 16 (- 681 address)) 16 (4vec hi lo)))))
 (make-event '(def-svtv-to-fsm-thm fq468-g50-enabled-activation-read-loads-the-addressed-cell
     :svtv-spec-thmname fq468-enabled-read-algebra
     :eliminate-override-vars :all :rule-classes nil)))
