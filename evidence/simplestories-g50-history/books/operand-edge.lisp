(in-package "SV")

(include-book "g50-reset-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

; Each override attaches to a named G50 RTL net for the local SAT proof.
; The admitted FSM theorem eliminates every override.
(defsvtv$ fq468-tile-edge :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low
   :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_machine.u_six_layers.u_datapath.u_projection.u_shared_engine.u_engine.weight_valid_i"
     valid :cond valid-c :output valid-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_projection.u_shared_engine.u_engine.weight_ready_o"
     ready :cond ready-c :output ready-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_projection.activation_q"
     operand :cond operand-c :output operand-seen))
   :outputs
   (("u_machine.u_machine.u_six_layers.u_datapath.u_projection.u_shared_engine.u_engine.g_tile[0].u_tile.accept_i" accept)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_projection.u_shared_engine.u_engine.g_tile[0].u_tile.activation_i" tile-input)))
  (:label rise :inputs (("core_clk_i" 1)))
  (:label after
   :inputs (("core_clk_i" 0))
   :outputs
   (("u_machine.u_machine.u_six_layers.u_datapath.u_projection.u_shared_engine.u_engine.g_tile[0].u_tile.activation_q" retained)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-tile-data)
 (make-event '(def-svtv-refinement fq468-tile-edge fq468-tile-data
               :svtv-spec fq468-tile-spec :inclusive-overridekeys t
               :fsm g50-candidate-board-fsm))

 (make-event '(def-svtv-generalized-thm fq468-tile-input-algebra
     :svtv fq468-tile-edge :svtv-spec fq468-tile-spec :unsigned-byte-hyps t
     :input-vars () :spec-override-vars () :override-vars (valid ready)
     :output-vars (accept)
     :hyp t
     :concl (equal accept (if (and (equal valid 1) (equal ready 1)) 1 0))))
 (make-event '(def-svtv-to-fsm-thm fq468-g50-tile-accept-is-the-physical-weight-handshake
     :svtv-spec-thmname fq468-tile-input-algebra
     :eliminate-override-vars :all :rule-classes nil))

 (make-event '(def-svtv-generalized-thm fq468-tile-retention-algebra
     :svtv fq468-tile-edge :svtv-spec fq468-tile-spec :unsigned-byte-hyps t
     :input-vars () :spec-override-vars () :override-vars (valid ready operand)
     :output-vars (retained)
     :hyp (and (equal valid 1) (equal ready 1))
     :concl (equal retained operand)))
 (make-event '(def-svtv-to-fsm-thm fq468-g50-accepted-weight-latches-the-read-operand-in-tile-0
     :svtv-spec-thmname fq468-tile-retention-algebra
     :eliminate-override-vars :all :rule-classes nil)))

; The flattened map names one physical net at both pins.
(defthm fq468-g50-physical-tile-input-is-the-projection-read-latch
  (equal (cadr (hons-get 'tile-input (fq468-tile-edge-fsm-output-map)))
         (cadr (hons-get 'operand-seen (fq468-tile-edge-fsm-output-map))))
  :hints (("Goal" :in-theory (enable fq468-tile-edge-fsm-output-map)))
  :rule-classes nil)

; At the final activation write for the 256-column projection, before any
; weight transfer, the physical activation read selects address zero.
(defsvtv$ fq468-prime-edge :design *g50-board-design*
 :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
 :stages
 ((:label low
   :inputs (("core_clk_i" 0))
   :overrides
   (("u_machine.u_machine.u_six_layers.u_datapath.u_projection.activation_store_write"
     write-enable :cond write-c :output write-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_projection.activation_count_q"
     count :cond count-c :output count-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_projection.columns_q"
     columns :cond columns-c :output columns-seen)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_projection.weight_transfer"
     transfer :cond transfer-c :output transfer-seen))
   :outputs
   (("u_machine.u_machine.u_six_layers.u_datapath.u_projection.activation_store_read" read-enable)
    ("u_machine.u_machine.u_six_layers.u_datapath.u_projection.activation_store_read_address" read-address)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-prime-data)
 (make-event '(def-svtv-refinement fq468-prime-edge fq468-prime-data
               :svtv-spec fq468-prime-spec :inclusive-overridekeys t
               :fsm g50-candidate-board-fsm))
 (make-event '(def-svtv-generalized-thm fq468-prime-algebra
     :svtv fq468-prime-edge :svtv-spec fq468-prime-spec :unsigned-byte-hyps t
     :input-vars () :spec-override-vars () :override-vars (write-enable count columns transfer)
     :output-vars (read-enable read-address)
     :hyp (and (equal write-enable 1) (equal count 255)
               (equal columns 256) (equal transfer 0))
     :concl (and (equal read-enable 1) (equal read-address 0))))
 (make-event '(def-svtv-to-fsm-thm fq468-g50-final-activation-write-primes-column-zero
     :svtv-spec-thmname fq468-prime-algebra
     :eliminate-override-vars :all :rule-classes nil)))
