(in-package "SV")

(include-book "terminal-final-rms-result-route" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defsvtv$ fq468-final-rms-control-route :design *g50-board-design*
  :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
  :stages
  ((:label sample
    :overrides
    (("u_machine.u_machine.u_token_shell.u_final_rmsnorm.state_q" phase :cond p-c :output phase-seen)
     ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.interface_live" live :cond l-c :output live-seen)
     ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.norm_result_valid" valid :cond v-c :output model-valid)
     ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.norm_done_valid" done :cond d-c :output model-done)
     ("u_machine.u_machine.u_token_shell.rms_result_ready" ready :cond r-c :output shell-ready)
     ("u_machine.u_machine.u_token_shell.rms_done_ready" done-ready :cond dr-c :output shell-done-ready))
    :outputs
    (("u_machine.u_machine.u_token_shell.rms_result_valid" shell-valid)
     ("u_machine.u_machine.u_token_shell.rms_done_valid" shell-done)
     ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.result_ready_i" model-ready)
     ("u_machine.u_machine.u_token_shell.u_final_rmsnorm.u_frozen_vector_normalizer.done_ready_i" model-done-ready)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-final-rms-control-route-data)
 (make-event
  '(def-svtv-refinement fq468-final-rms-control-route fq468-final-rms-control-route-data
     :svtv-spec fq468-final-rms-control-route-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-final-rms-control-route-algebra
     :svtv fq468-final-rms-control-route :svtv-spec fq468-final-rms-control-route-spec
     :input-vars () :spec-override-vars () :override-vars (valid done ready done-ready)
     :override-var-bindings ((phase 14) (live 1))
     :unsigned-byte-hyps t :output-vars (shell-valid shell-done model-ready model-done-ready)
     :concl (and (equal shell-valid valid) (equal shell-done done)
                 (equal model-ready ready) (equal model-done-ready done-ready))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-final-rms-normalizer-controls-reach-the-shell
     :svtv-spec-thmname fq468-final-rms-control-route-algebra
     :eliminate-override-vars :all :rule-classes nil)))

(defund fq468-final-rms-control-route-pin (key k outs)
  (lhs-eval-zx (cadr (hons-get key (fq468-final-rms-control-route-fsm-output-map))) (nth k outs)))

(defthm fq468-g50-final-rms-capture-observes-the-routed-valid-pins
  (and (equal (fq468-final-rms-result-capture-pin 'valid-seen k outs)
              (fq468-final-rms-control-route-pin 'shell-valid k outs))
       (equal (fq468-final-rms-result-capture-pin 'done-seen k outs)
              (fq468-final-rms-control-route-pin 'shell-done k outs)))
  :hints (("Goal"
           :in-theory (e/d (fq468-final-rms-control-route-pin fq468-final-rms-result-capture-pin)
                           (lhs-eval-zx nth))))
  :rule-classes nil)
