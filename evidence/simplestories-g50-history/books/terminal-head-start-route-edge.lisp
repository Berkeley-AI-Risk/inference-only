(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-head-start-route ()
  (let* ((p "u_machine.u_machine.u_six_layers.")
         (dp (concatenate 'string p "u_datapath.")))
    `(defsvtv$ fq468-head-start-route :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string p "private_head_start_valid_i") shell-valid
           :cond sv-c :output shell-valid-seen)
          (,(concatenate 'string p "datapath_head_start_ready") dp-ready
           :cond dr-c :output dp-ready-seen)
          (,(concatenate 'string p "sequence_busy") sequence-busy
           :cond sb-c :output busy-seen)
          (,(concatenate 'string p "start_valid_i") sequence-start
           :cond ss-c :output sequence-start-seen))
         :outputs
         ((,(concatenate 'string dp "private_head_start_valid_i") datapath-valid)
          (,(concatenate 'string p "private_head_start_ready_o") shell-ready)))))))

(fq468-define-head-start-route)

(defmacro fq468-head-start-route-theorem (name algebra vars outputs concl)
  `(progn
     (make-event
      '(def-svtv-generalized-thm ,algebra
         :svtv fq468-head-start-route :svtv-spec fq468-head-start-route-spec
         :input-vars () :spec-override-vars () :override-vars ,vars
         :override-var-bindings ((sequence-busy 0) (sequence-start 0))
         :unsigned-byte-hyps t :output-vars ,outputs :concl ,concl))
     (make-event
      '(def-svtv-to-fsm-thm ,name :svtv-spec-thmname ,algebra
         :eliminate-override-vars :all :rule-classes nil))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-head-start-route-data)
 (make-event
  '(def-svtv-refinement fq468-head-start-route fq468-head-start-route-data
     :svtv-spec fq468-head-start-route-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (fq468-head-start-route-theorem
  fq468-g50-idle-sequence-passes-the-shell-head-start-to-the-datapath
  fq468-head-start-route-valid-algebra
  (shell-valid) (datapath-valid)
  (equal datapath-valid shell-valid))
 (fq468-head-start-route-theorem
  fq468-g50-idle-sequence-passes-the-datapath-head-start-ready-to-the-shell
  fq468-head-start-route-ready-algebra
  (dp-ready) (shell-ready)
  (equal shell-ready dp-ready)))
