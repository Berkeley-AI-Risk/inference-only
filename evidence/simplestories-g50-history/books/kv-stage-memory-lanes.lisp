(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "std/strings/decimal" :dir :system)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "centaur/sv/svtv/override-part-selects" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defun fq468-kv-stage-lane-name (prefix lane suffix)
  (intern-in-package-of-symbol (concatenate 'string prefix (str::natstr lane) suffix) 'fq468))

(defmacro fq468-define-kv-stage-memory-lane (lane)
  (let* ((prefix "FQ468-G50-KV-STAGE-LANE-")
         (view (fq468-kv-stage-lane-name prefix lane "-PORTS"))
         (data (fq468-kv-stage-lane-name prefix lane "-DATA"))
         (spec (fq468-kv-stage-lane-name prefix lane "-SPEC"))
         (write-algebra (fq468-kv-stage-lane-name prefix lane "-WRITE-ALGEBRA"))
         (hold-algebra (fq468-kv-stage-lane-name prefix lane "-HOLD-ALGEBRA"))
         (write-edge (fq468-kv-stage-lane-name prefix lane "-WRITES-ITS-SELECTED-CELL"))
         (hold-edge (fq468-kv-stage-lane-name prefix lane "-RETAINS-AN-UNTOUCHED-CELL"))
         (p "u_machine.u_machine.u_six_layers.u_datapath.u_kv_cache.")
         (memory (concatenate 'string p "g_stage_memory[" (str::natstr lane) "].memory"))
         (watched-write '(4vec-part-select (* 32 (- 7 (logtail 4 coordinate))) 32 next-memory))
         (watched-hold '(4vec-part-select (* 32 (- 7 address)) 32 next-memory))
         (before '(4vec-part-select (* 32 (- 7 address)) 32 (4vec hi lo))))
    `(progn
       (defsvtv$ ,view :design *g50-board-design*
         :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
         :stages
         ((:label low :inputs (("core_clk_i" 0))
           :overrides
           ((,memory memory :cond memory-c :output memory-seen)
            (,(concatenate 'string p "stage_memory_write") writing :cond write-c :output write-seen)
            (,(concatenate 'string p "expected_coordinate_q") coordinate :cond coord-c :output coordinate-seen)
            (,(concatenate 'string p "stage_key_i") key :cond key-c :output key-seen)
            (,(concatenate 'string p "stage_value_i") value :cond value-c :output value-seen)))
          (:label rise :inputs (("core_clk_i" 1))
           :overrides
           ((,(concatenate 'string p "stage_memory_write") rise-writing :cond rwrite-c :output rise-write-seen)
            (,(concatenate 'string p "expected_coordinate_q") rise-coordinate :cond rcoord-c :output rise-coordinate-seen)
            (,(concatenate 'string p "stage_key_i") rise-key :cond rkey-c :output rise-key-seen)
            (,(concatenate 'string p "stage_value_i") rise-value :cond rvalue-c :output rise-value-seen)))
          (:label after :inputs (("core_clk_i" 0))
           :outputs ((,memory next-memory)))))
       (def-svtv-data-export ,data)
       (make-event
        '(def-svtv-refinement ,view ,data :svtv-spec ,spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
       (make-event
        '(def-svtv-generalized-thm ,write-algebra
           :svtv ,view :svtv-spec ,spec :input-vars () :spec-override-vars ()
           :override-vars (coordinate key value)
           :override-var-bindings ((writing 1) (rise-writing 1) (rise-coordinate coordinate)
                                   (rise-key key) (rise-value value))
           :unsigned-byte-hyps t :output-vars (next-memory)
           :output-parts (,watched-write)
           :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
           :hyp (equal (loghead 4 coordinate) ,lane)
           :concl (equal ,watched-write (logapp 16 key value))))
       (make-event
        '(def-svtv-to-fsm-thm ,write-edge :svtv-spec-thmname ,write-algebra
           :eliminate-override-vars :all :rule-classes nil))
       (make-event
        '(def-svtv-generalized-thm ,hold-algebra
           :svtv ,view :svtv-spec ,spec :input-vars () :spec-override-vars ()
           :override-vars (writing coordinate)
           :override-var-bindings ((memory (4vec hi lo)) (rise-writing writing) (rise-coordinate coordinate))
           :lemma-svtv-run-args (:boolvars nil) :unsigned-byte-hyps t :output-vars (next-memory)
           :output-parts (,watched-hold)
           :enable (part-select-of-svex-env-lookup-when-integerp-and-<<=)
           :hyp (and (unsigned-byte-p 3 address) (unsigned-byte-p 256 hi) (unsigned-byte-p 256 lo)
                     (or (equal writing 0)
                         (not (equal (loghead 4 coordinate) ,lane))
                         (not (equal (logtail 4 coordinate) address)))
                     (integerp ,before))
           :concl (equal ,watched-hold ,before)))
       (make-event
        '(def-svtv-to-fsm-thm ,hold-edge :svtv-spec-thmname ,hold-algebra
           :eliminate-override-vars :all :rule-classes nil)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-define-kv-stage-memory-lane 0)
 (fq468-define-kv-stage-memory-lane 1)
 (fq468-define-kv-stage-memory-lane 2)
 (fq468-define-kv-stage-memory-lane 3)
 (fq468-define-kv-stage-memory-lane 4)
 (fq468-define-kv-stage-memory-lane 5)
 (fq468-define-kv-stage-memory-lane 6)
 (fq468-define-kv-stage-memory-lane 7)
 (fq468-define-kv-stage-memory-lane 8)
 (fq468-define-kv-stage-memory-lane 9)
 (fq468-define-kv-stage-memory-lane 10)
 (fq468-define-kv-stage-memory-lane 11)
 (fq468-define-kv-stage-memory-lane 12)
 (fq468-define-kv-stage-memory-lane 13)
 (fq468-define-kv-stage-memory-lane 14)
 (fq468-define-kv-stage-memory-lane 15))
