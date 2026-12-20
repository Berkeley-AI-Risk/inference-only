(in-package "SV")

(include-book "projection-normalizer-shift" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-projection-shift-retirement ()
  (let* ((normalizer "u_machine.u_machine.u_six_layers.u_datapath.u_normalizer.")
         (path (concatenate 'string normalizer "u_shift.")))
    `(defsvtv$ fq468-projection-shift-retirement :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string path "rst_n") reset :cond reset-c :output reset-seen)
          (,(concatenate 'string path "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string path "state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string normalizer "state_q") controller :cond controller-c :output controller-seen)
          (,(concatenate 'string path "response_valid_o") valid :cond valid-c :output valid-seen)
          (,(concatenate 'string path "response_ready_i") ready :cond ready-c :output ready-seen)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides ((,(concatenate 'string path "rst_n") rise-reset :cond rise-reset-c :output rise-reset-seen)
                     (,(concatenate 'string path "clear_i") rise-clear :cond rise-clear-c :output rise-clear-seen)))
        (:label after :inputs (("core_clk_i" 0))
         :overrides ((,(concatenate 'string path "rst_n") after-reset :cond after-reset-c :output after-reset-seen))
         :outputs ((,(concatenate 'string path "state_q") next-phase)
                   (,(concatenate 'string path "response_valid_o") next-valid)))))))

(fq468-define-projection-shift-retirement)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-projection-shift-retirement-data)
 (make-event
  '(def-svtv-refinement fq468-projection-shift-retirement fq468-projection-shift-retirement-data
     :svtv-spec fq468-projection-shift-retirement-spec
     :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-shift-retirement-algebra
     :svtv fq468-projection-shift-retirement :svtv-spec fq468-projection-shift-retirement-spec
     :input-vars () :spec-override-vars () :override-vars ()
     :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1) (clear 0) (rise-clear 0)
                             (phase 5) (valid 1) (ready 1))
     :unsigned-byte-hyps t :output-vars (next-phase next-valid)
     :concl (and (equal next-phase 0) (equal next-valid 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-shift-response-consumption-makes-the-shifter-idle
     :svtv-spec-thmname fq468-projection-shift-retirement-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-projection-unrequested-shift-holds-idle-algebra
     :svtv fq468-projection-shift-retirement :svtv-spec fq468-projection-shift-retirement-spec
     :input-vars () :spec-override-vars () :override-vars (controller)
     :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1) (clear 0) (rise-clear 0)
                             (phase 0) (valid 0))
     :unsigned-byte-hyps t :output-vars (next-phase next-valid)
     :hyp (not (member-equal controller '(5 8)))
     :concl (and (equal next-phase 0) (equal next-valid 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-projection-shifter-stays-idle-outside-issue
     :svtv-spec-thmname fq468-projection-unrequested-shift-holds-idle-algebra
     :eliminate-override-vars :all :rule-classes nil)))
