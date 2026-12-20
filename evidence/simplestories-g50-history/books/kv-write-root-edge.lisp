(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-kv-write-root-ports ()
  (let ((p "u_machine.u_machine."))
    `(defsvtv$ fq468-kv-write-root-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string p "root_terminal") terminal :cond terminal-c :output terminal-seen)
          (,(concatenate 'string p "child_kv_write_req_valid") child-valid :cond cv-c :output child-valid-seen)
          (,(concatenate 'string p "kv_write_req_ready_i") root-ready :cond rr-c :output root-ready-seen)
          (,(concatenate 'string p "kv_write_cpl_valid_i") root-complete :cond rc-c :output root-complete-seen)
          (,(concatenate 'string p "child_kv_write_cpl_ready") child-complete-ready :cond ccr-c
           :output child-complete-ready-seen))
         :outputs
         ((,(concatenate 'string p "kv_write_req_valid_o") root-valid)
          (,(concatenate 'string p "child_kv_write_req_ready") child-ready)
          (,(concatenate 'string p "child_kv_write_cpl_valid") child-complete)
          (,(concatenate 'string p "kv_write_cpl_ready_o") root-complete-ready)))))))

(fq468-define-kv-write-root-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-kv-write-root-data)
 (make-event
  '(def-svtv-refinement fq468-kv-write-root-ports fq468-kv-write-root-data
     :svtv-spec fq468-kv-write-root-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-kv-write-root-gate-algebra
     :svtv fq468-kv-write-root-ports :svtv-spec fq468-kv-write-root-spec
     :input-vars () :spec-override-vars ()
     :override-vars (terminal child-valid root-ready root-complete child-complete-ready)
     :unsigned-byte-hyps t :output-vars (root-valid child-ready child-complete root-complete-ready)
     :concl (if (equal terminal 0)
                (and (equal root-valid child-valid)
                     (equal child-ready root-ready)
                     (equal child-complete root-complete)
                     (equal root-complete-ready child-complete-ready))
              (and (equal root-valid 0)
                   (equal child-ready 0)
                   (equal child-complete 0)
                   (equal root-complete-ready 1)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-write-root-gate-forwards-live-handshakes-and-drains-on-fault
     :svtv-spec-thmname fq468-kv-write-root-gate-algebra
     :eliminate-override-vars :all :rule-classes nil)))
