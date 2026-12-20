(in-package "SV")

(include-book "terminal-rms-capture-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-final-rms-result-route ()
  (let* ((shell "u_machine.u_machine.u_token_shell.")
         (rms (concatenate 'string shell "u_final_rmsnorm."))
         (normalizer (concatenate 'string rms "u_frozen_vector_normalizer.")))
    `(defsvtv$ fq468-final-rms-result-route :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label sample
         :overrides
         ((,(concatenate 'string rms "state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string rms "interface_live") live :cond live-c :output live-seen)
          (,(concatenate 'string normalizer "result_valid_o") valid :cond valid-c :output valid-seen)
          (,(concatenate 'string normalizer "result_row_index_o") row :cond row-c :output normalizer-row)
          (,(concatenate 'string normalizer "result_mantissa_o") word :cond word-c :output normalizer-word)
          (,(concatenate 'string normalizer "result_exponent_o") exponent :cond exp-c :output normalizer-exponent)
          (,(concatenate 'string normalizer "result_last_o") tail :cond tail-c :output normalizer-tail)
          (,(concatenate 'string normalizer "done_valid_o") done :cond done-c :output done-seen)
          (,(concatenate 'string shell "rms_result_ready") ready :cond ready-c :output ready-seen)
          (,(concatenate 'string shell "rms_done_ready") done-ready :cond dr-c :output dr-seen))
         :outputs
         ((,(concatenate 'string shell "rms_result_valid") shell-valid)
          (,(concatenate 'string shell "rms_done_valid") shell-done)
          (,(concatenate 'string shell "rms_result_index") shell-row)
          (,(concatenate 'string shell "rms_result_mantissa") shell-word)
          (,(concatenate 'string shell "rms_result_exponent") shell-exponent)
          (,(concatenate 'string shell "rms_result_last") shell-tail)
          (,(concatenate 'string normalizer "result_ready_i") normalizer-ready)
          (,(concatenate 'string normalizer "done_ready_i") normalizer-done-ready)))))))

(fq468-define-final-rms-result-route)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-final-rms-result-route-data)
 (make-event
  '(def-svtv-refinement fq468-final-rms-result-route fq468-final-rms-result-route-data
     :svtv-spec fq468-final-rms-result-route-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-final-rms-normalizer-handshake-algebra
     :svtv fq468-final-rms-result-route :svtv-spec fq468-final-rms-result-route-spec
     :input-vars () :spec-override-vars () :override-vars (valid done ready done-ready)
     :override-var-bindings ((phase 14) (live 1))
     :unsigned-byte-hyps t :output-vars (shell-valid shell-done normalizer-ready normalizer-done-ready)
     :concl (and (equal shell-valid valid) (equal shell-done done)
                 (equal normalizer-ready ready) (equal normalizer-done-ready done-ready))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-final-rms-shares-the-normalizer-result-and-done-handshakes
     :svtv-spec-thmname fq468-final-rms-normalizer-handshake-algebra
     :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-final-rms-normalizer-payload-algebra
     :svtv fq468-final-rms-result-route :svtv-spec fq468-final-rms-result-route-spec
     :input-vars () :spec-override-vars () :override-vars (row word exponent tail)
     :unsigned-byte-hyps t :output-vars (shell-row shell-word shell-exponent shell-tail)
     :concl (and (equal shell-row (loghead 8 row)) (equal shell-word word)
                 (equal shell-exponent exponent) (equal shell-tail tail))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-final-rms-routes-the-normalizer-result-payload-to-the-shell
     :svtv-spec-thmname fq468-final-rms-normalizer-payload-algebra
     :eliminate-override-vars :all :rule-classes nil)))

(defund fq468-final-rms-result-route-pin (key k outs)
  (lhs-eval-zx (cadr (hons-get key (fq468-final-rms-result-route-fsm-output-map))) (nth k outs)))

(defund fq468-final-rms-result-capture-pin (key k outs)
  (lhs-eval-zx (cadr (hons-get key (fq468-terminal-rms-capture-fsm-output-map))) (nth k outs)))

(defthm fq468-g50-final-rms-capture-observes-the-routed-result-payload
  (and (equal (fq468-final-rms-result-capture-pin 'result-seen k outs)
              (fq468-final-rms-result-route-pin 'shell-row k outs))
       (equal (fq468-final-rms-result-capture-pin 'word-seen k outs)
              (fq468-final-rms-result-route-pin 'shell-word k outs))
       (equal (fq468-final-rms-result-capture-pin 'exp-seen k outs)
              (fq468-final-rms-result-route-pin 'shell-exponent k outs))
       (equal (fq468-final-rms-result-capture-pin 'tail-seen k outs)
              (fq468-final-rms-result-route-pin 'shell-tail k outs)))
  :hints (("Goal" :in-theory (e/d (fq468-final-rms-result-route-pin fq468-final-rms-result-capture-pin)
                                  (lhs-eval-zx nth))
           :do-not-induct t))
  :rule-classes nil)
