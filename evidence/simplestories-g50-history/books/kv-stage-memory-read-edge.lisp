(in-package "SV")

(include-book "kv-stage-memory-lanes" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "centaur/sv/svtv/override-part-selects" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-kv-stage-lane-read (lane)
  (let* ((prefix "FQ468-G50-KV-STAGE-LANE-")
         (view (fq468-kv-stage-lane-name prefix lane "-READ-PORTS"))
         (data (fq468-kv-stage-lane-name prefix lane "-READ-DATA"))
         (spec (fq468-kv-stage-lane-name prefix lane "-READ-SPEC"))
         (algebra (fq468-kv-stage-lane-name prefix lane "-READ-ALGEBRA"))
         (theorem (fq468-kv-stage-lane-name prefix lane "-READS-ITS-ADDRESSED-CELL"))
         (cache "u_machine.u_machine.u_six_layers.u_datapath.u_kv_cache.")
         (lane-path (concatenate 'string cache "g_stage_memory[" (str::natstr lane) "]."))
         (cell '(4vec-part-select (* 32 (- 7 address)) 32 (4vec hi lo))))
    `(progn
       (defsvtv$ ,view :design *g50-board-design*
         :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
         :stages
         ((:label sample :inputs (("core_clk_i" 0))
           :overrides
           ((,(concatenate 'string cache "stage_memory_address") address :cond address-c :output address-seen)
            (,(concatenate 'string lane-path "memory") memory :cond memory-c :output memory-seen))
           :outputs ((,(concatenate 'string lane-path "pair_data") pair)))))
       (def-svtv-data-export ,data)
       (make-event
        '(def-svtv-refinement ,view ,data :svtv-spec ,spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
       (make-event
        '(def-svtv-generalized-thm ,algebra
           :svtv ,view :svtv-spec ,spec :input-vars () :spec-override-vars ()
           :override-vars (address) :override-var-bindings ((memory (4vec hi lo)))
           :lemma-svtv-run-args (:boolvars nil) :unsigned-byte-hyps t :output-vars (pair)
           :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
           :hyp (and (unsigned-byte-p 256 hi) (unsigned-byte-p 256 lo) (integerp ,cell))
           :concl (equal pair ,cell)))
       (make-event
        '(def-svtv-to-fsm-thm ,theorem :svtv-spec-thmname ,algebra
           :eliminate-override-vars :all :rule-classes nil)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-define-kv-stage-lane-read 0)
 (fq468-define-kv-stage-lane-read 1)
 (fq468-define-kv-stage-lane-read 2)
 (fq468-define-kv-stage-lane-read 3)
 (fq468-define-kv-stage-lane-read 4)
 (fq468-define-kv-stage-lane-read 5)
 (fq468-define-kv-stage-lane-read 6)
 (fq468-define-kv-stage-lane-read 7)
 (fq468-define-kv-stage-lane-read 8)
 (fq468-define-kv-stage-lane-read 9)
 (fq468-define-kv-stage-lane-read 10)
 (fq468-define-kv-stage-lane-read 11)
 (fq468-define-kv-stage-lane-read 12)
 (fq468-define-kv-stage-lane-read 13)
 (fq468-define-kv-stage-lane-read 14)
 (fq468-define-kv-stage-lane-read 15))
