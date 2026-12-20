(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-kv-stage-memory-write-view ()
  (let ((p "u_machine.u_machine.u_six_layers.u_datapath.u_kv_cache."))
    `(defsvtv$ fq468-kv-stage-memory-write-view :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label sample :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string p "stage_payload_valid_i") valid :cond valid-c :output valid-seen)
          (,(concatenate 'string p "stage_payload_ready_o") ready :cond ready-c :output ready-seen)
          (,(concatenate 'string p "stage_coordinate_i") coordinate :cond coordinate-c :output coordinate-seen)
          (,(concatenate 'string p "expected_coordinate_q") expected :cond expected-c :output expected-seen)
          (,(concatenate 'string p "stage_last_i") last-row :cond last-c :output last-seen)
          (,(concatenate 'string p "stage_key_i") key :cond key-c :output key-seen)
          (,(concatenate 'string p "stage_value_i") value :cond value-c :output value-seen))
         :outputs
         ((,(concatenate 'string p "stage_payload_legal") legal)
          (,(concatenate 'string p "stage_memory_write") write)))))))

(fq468-define-kv-stage-memory-write-view)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-kv-stage-memory-write-data)
 (make-event
  '(def-svtv-refinement fq468-kv-stage-memory-write-view fq468-kv-stage-memory-write-data
     :svtv-spec fq468-kv-stage-memory-write-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-kv-stage-memory-write-gate-algebra
     :svtv fq468-kv-stage-memory-write-view :svtv-spec fq468-kv-stage-memory-write-spec
     :input-vars () :spec-override-vars () :override-vars (valid ready coordinate expected last-row key value)
     :unsigned-byte-hyps t :output-vars (legal write)
     :concl (let ((pair-ok (and (equal coordinate expected)
                                (equal last-row (if (equal expected 127) 1 0))
                                (not (equal key #x8000)) (not (equal value #x8000)))))
              (and (equal legal (if pair-ok 1 0))
                   (equal write (if (and (equal valid 1) (equal ready 1) pair-ok) 1 0))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-stage-memory-writes-only-a-legal-accepted-pair
     :svtv-spec-thmname fq468-kv-stage-memory-write-gate-algebra
     :eliminate-override-vars :all :rule-classes nil)))
