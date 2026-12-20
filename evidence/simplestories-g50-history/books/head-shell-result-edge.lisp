(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-head-shell-result ()
  (let ((path "u_machine.u_machine.u_token_shell."))
    `(defsvtv$ fq468-head-shell-result :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label sample :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string path "state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string path "fail_q") fault :cond fail-c :output fail-seen)
          (,(concatenate 'string path "child_fault") child-fault :cond child-c :output child-seen)
          (,(concatenate 'string path "upstream_fault_i") upstream :cond upstream-c :output upstream-seen)
          (,(concatenate 'string path "clear_i") clear :cond clear-c :output clear-seen)
          (,(concatenate 'string path "argmax_row_ready") argmax-ready :cond ar-c :output ar-seen)
          (,(concatenate 'string path "private_head_result_valid_i") valid :cond valid-c :output valid-seen)
          (,(concatenate 'string path "private_head_result_last_i") last-row :cond last-c :output last-seen)
          (,(concatenate 'string path "private_head_result_ready_o") shell-ready :cond sr-c :output sr-seen))
         :outputs
         ((,(concatenate 'string path "fail_closed_o") shell-fault)
          (,(concatenate 'string path "private_layer_clear_o") layer-clear)
          (,(concatenate 'string path "u_exact_argmax.row_valid_i") argmax-valid)
          (,(concatenate 'string path "head_result_transfer") take-row)
          (,(concatenate 'string path "head_last_transfer") take-last)))))))

(fq468-define-head-shell-result)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-head-shell-result-data)
 (make-event
  '(def-svtv-refinement fq468-head-shell-result fq468-head-shell-result-data
     :svtv-spec fq468-head-shell-result-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))

 (make-event
  '(def-svtv-generalized-thm fq468-head-shell-ready-algebra
     :svtv fq468-head-shell-result :svtv-spec fq468-head-shell-result-spec
     :input-vars () :spec-override-vars ()
     :override-vars (phase fault child-fault upstream clear argmax-ready)
     :unsigned-byte-hyps t :output-vars (shell-fault layer-clear sr-seen)
     :concl (let ((failed (or (equal fault 1) (equal child-fault 1)
                              (equal upstream 1) (equal phase 31))))
              (and (equal shell-fault (if failed 1 0))
                   (equal layer-clear clear)
                   (equal sr-seen
                          (if (and (equal phase 20) (not failed) (equal clear 0)
                                   (equal argmax-ready 1)) 1 0))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-head-shell-qualifies-ready-with-scan-and-faults
     :svtv-spec-thmname fq468-head-shell-ready-algebra
     :eliminate-override-vars :all :rule-classes nil))

 (make-event
  '(def-svtv-generalized-thm fq468-head-shell-transfer-algebra
     :svtv fq468-head-shell-result :svtv-spec fq468-head-shell-result-spec
     :input-vars () :spec-override-vars ()
     :override-vars (phase valid last-row shell-ready)
     :unsigned-byte-hyps t :output-vars (argmax-valid take-row take-last)
     :concl (let ((transfer (and (equal valid 1) (equal shell-ready 1))))
              (and (equal argmax-valid (if (and (equal phase 20) (equal valid 1)) 1 0))
                   (equal take-row (if transfer 1 0))
                   (equal take-last (if (and transfer (equal last-row 1)) 1 0))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-head-shell-transfer-and-tail-match-its-handshake
     :svtv-spec-thmname fq468-head-shell-transfer-algebra
     :eliminate-override-vars :all :rule-classes nil)))
