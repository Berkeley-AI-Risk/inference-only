(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "std/strings/decimal" :dir :system)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defun fq468-kv-write-lane-symbol (prefix lane)
  (intern-in-package-of-symbol (concatenate 'string prefix (str::natstr lane)) 'fq468))

(defun fq468-kv-write-lane-probes (prefix lane count)
  (if (zp count)
      nil
    (cons (list (concatenate 'string prefix "g_stage_memory[" (str::natstr lane) "].pair_data")
                (fq468-kv-write-lane-symbol "PAIR-" lane)
                :cond (fq468-kv-write-lane-symbol "PAIR-C-" lane)
                :output (fq468-kv-write-lane-symbol "PAIR-SEEN-" lane))
          (fq468-kv-write-lane-probes prefix (+ 1 lane) (1- count)))))

(defun fq468-kv-write-pack-selected-pairs (pairs value-p)
  (if (endp pairs)
      0
    (logapp 16 (if value-p (logtail 16 (car pairs)) (car pairs))
            (fq468-kv-write-pack-selected-pairs (cdr pairs) value-p))))

(defun fq468-kv-write-lane-variables (probes)
  (if (endp probes)
      nil
    (cons (cadar probes) (fq468-kv-write-lane-variables (cdr probes)))))

(defmacro fq468-define-kv-write-data-ports ()
  (let ((p "u_machine.u_machine.u_six_layers.u_datapath.u_kv_cache."))
    `(defsvtv$ fq468-kv-write-data-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label sample :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string p "state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string p "write_head_q") head :cond head-c :output head-seen)
          (,(concatenate 'string p "write_word_q") word :cond word-c :output word-seen)
          (,(concatenate 'string p "pending_key_exponents_q") key-exp :cond ke-c :output ke-seen)
          (,(concatenate 'string p "pending_value_exponents_q") value-exp :cond ve-c :output ve-seen)
          (,(concatenate 'string p "live") live :cond live-c :output live-seen)
          (,(concatenate 'string p "write_mapper_command_valid") mapper-valid :cond mv-c :output mv-seen)
          (,(concatenate 'string p "write_mapper_direction") mapper-direction :cond md-c :output md-seen)
          (,(concatenate 'string p "write_mapper_reject") mapper-reject :cond mr-c :output mr-seen)
          ,@(fq468-kv-write-lane-probes p 0 16))
         :outputs
         ((,(concatenate 'string p "stage_memory_address") address)
          (,(concatenate 'string p "stage_memory_data") selected-data)
          (,(concatenate 'string p "kv_write_req_valid_o") write-valid)
          (,(concatenate 'string p "kv_write_req_data_o") write-data)))))))

(fq468-define-kv-write-data-ports)

(defmacro fq468-define-kv-write-data-algebra ()
  (let ((pairs (fq468-kv-write-lane-variables (fq468-kv-write-lane-probes "" 0 16))))
    `(def-svtv-generalized-thm fq468-kv-write-data-algebra
       :svtv fq468-kv-write-data-ports :svtv-spec fq468-kv-write-data-spec
       :input-vars () :spec-override-vars ()
       :override-vars (head word key-exp value-exp ,@pairs)
       :override-var-bindings ((phase 2) (live 1) (mapper-valid 1) (mapper-direction 1) (mapper-reject 0))
       :unsigned-byte-hyps t
       :output-vars (address selected-data write-valid write-data)
       :hyp (< word 9)
       :concl
       (let ((expected
              (if (< word 8)
                  (fq468-kv-write-pack-selected-pairs (list ,@pairs) (<= 4 word))
                (logapp 8 (logtail (* 8 head) key-exp)
                        (loghead 8 (logtail (* 8 head) value-exp))))))
         (and (equal address (logapp 2 word head))
              (equal selected-data expected)
              (equal write-valid 1)
              (equal write-data expected))))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-kv-write-data-export)
 (make-event
  '(def-svtv-refinement fq468-kv-write-data-ports fq468-kv-write-data-export
     :svtv-spec fq468-kv-write-data-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event '(fq468-define-kv-write-data-algebra))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-write-mux-packs-sixteen-selected-lanes-or-the-exponents
     :svtv-spec-thmname fq468-kv-write-data-algebra
     :eliminate-override-vars :all :rule-classes nil)))
