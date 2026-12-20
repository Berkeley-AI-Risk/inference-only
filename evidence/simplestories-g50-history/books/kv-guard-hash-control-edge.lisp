(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defund fq468-kv-hash-next-phase (phase chunk slot total begin-ready word-ready)
  (case phase
    (10 (if (equal begin-ready 1) 11 10))
    (11 12)
    (12 (if (equal chunk 7) 13 11))
    (13 (cond ((equal word-ready 0) 13)
              ((equal (+ 1 slot) total) 14)
              (t 11)))
    (otherwise phase)))

(defund fq468-kv-hash-next-chunk (phase chunk slot total begin-ready word-ready)
  (cond ((and (equal phase 10) (equal begin-ready 1)) 0)
        ((equal phase 12) (loghead 3 (+ 1 chunk)))
        ((and (equal phase 13) (equal word-ready 1) (< (+ 1 slot) total)) 0)
        (t chunk)))

(defund fq468-kv-hash-across-word (phase slot total word-ready)
  (and (equal phase 13) (equal word-ready 1) (< (+ 1 slot) total)))

(defun fq468-kv-hash-register-ports (prefix registers afterp)
  (if (endp registers)
      nil
    (b* (((list path name condition seen next) (car registers))
         (full-path (concatenate 'string prefix path)))
      (cons (if afterp (list full-path next) (list full-path name :cond condition :output seen))
            (fq468-kv-hash-register-ports prefix (cdr registers) afterp)))))

(defmacro fq468-define-kv-guard-hash-control-ports ()
  (let ((prefix "u_machine.u_kv_integrity.")
        (registers '(("state_q" phase phase-c phase-seen next-phase)
                     ("chunk_q" chunk chunk-c chunk-seen next-chunk)
                     ("owner_q" owner owner-c owner-seen next-owner)
                     ("aborted_q" aborted aborted-c aborted-seen next-aborted)
                     ("hash_write_q" writing writing-c writing-seen next-writing)
                     ("hash_slot_q" slot slot-c slot-seen next-slot)
                     ("total_slots_q" total total-c total-seen next-total)
                     ("hash_position_q" position pos-c position-seen next-position)
                     ("hash_group_word_q" ordinal ordinal-c ordinal-seen next-ordinal)
                     ("group_head_q" head head-c head-seen next-head)
                     ("role_q" role role-c role-seen next-role)
                     ("layer_q" layer layer-c layer-seen next-layer)
                     ("page_q" page page-c page-seen next-page)
                     ("positions_q" extent extent-c extent-seen next-extent)
                     ("epoch_q" epoch epoch-c epoch-seen next-epoch))))
    `(defsvtv$ fq468-kv-guard-hash-control-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0) ("reset_n_i" 1 :hold 2))
         :overrides
         (,@(fq468-kv-hash-register-ports prefix registers nil)
          (,(concatenate 'string prefix "clear_i") clear-low :cond clear-l-c :output clear-low-seen)
          (,(concatenate 'string prefix "terminal_now") terminal-low :cond term-l-c :output terminal-low-seen)
          (,(concatenate 'string prefix "hash_begin_ready") begin-ready :cond begin-c :output begin-ready-seen)
          (,(concatenate 'string prefix "hash_word_ready") word-ready :cond word-c :output word-ready-seen))
         :outputs ((,(concatenate 'string prefix "live") live-seen)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides
         ((,(concatenate 'string prefix "clear_i") clear-rise :cond clear-r-c :output clear-rise-seen)
          (,(concatenate 'string prefix "terminal_now") terminal-rise :cond term-r-c :output terminal-rise-seen)
          (,(concatenate 'string prefix "hash_begin_ready") begin-rise :cond begin-r-c :output begin-rise-seen)
          (,(concatenate 'string prefix "hash_word_ready") word-rise :cond word-r-c :output word-rise-seen)))
        (:label after :inputs (("core_clk_i" 0) ("reset_n_i" 1))
         :outputs
         ,(fq468-kv-hash-register-ports prefix registers t))))))

(fq468-define-kv-guard-hash-control-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-kv-guard-hash-control-data)
 (make-event
  '(def-svtv-refinement fq468-kv-guard-hash-control-ports fq468-kv-guard-hash-control-data
     :svtv-spec fq468-kv-guard-hash-control-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-kv-guard-hash-control-algebra
     :svtv fq468-kv-guard-hash-control-ports :svtv-spec fq468-kv-guard-hash-control-spec
     :input-vars () :spec-override-vars ()
     :override-vars (phase chunk owner writing slot total position ordinal head role layer page extent epoch
                     begin-ready word-ready)
     :override-var-bindings ((clear-low 0) (terminal-low 0) (clear-rise 0) (terminal-rise 0) (aborted 0)
                             (begin-rise begin-ready) (word-rise word-ready))
     :unsigned-byte-hyps t
     :output-vars (next-phase next-chunk next-owner next-aborted next-writing
                   next-slot next-total next-position next-ordinal next-head next-role
                   next-layer next-page next-extent next-epoch)
     :hyp (and (member-equal phase '(10 11 12 13)) (unsigned-byte-p 7 slot)
               (< slot total) (< ordinal 5))
     :enable (fq468-kv-hash-next-phase fq468-kv-hash-next-chunk fq468-kv-hash-across-word)
     :concl
     (let ((move (fq468-kv-hash-across-word phase slot total word-ready)))
       (and (equal next-phase (fq468-kv-hash-next-phase phase chunk slot total begin-ready word-ready))
            (equal next-chunk (fq468-kv-hash-next-chunk phase chunk slot total begin-ready word-ready))
            (equal next-owner owner) (equal next-aborted 0) (equal next-writing writing)
            (equal next-slot (if move (+ 1 slot) slot)) (equal next-total total)
            (equal next-position (if (and move (equal ordinal 4)) (loghead 4 (+ 1 position)) position))
            (equal next-ordinal (if move (if (equal ordinal 4) 0 (+ 1 ordinal)) ordinal))
            (equal next-head head) (equal next-role role) (equal next-layer layer)
            (equal next-page page) (equal next-extent extent) (equal next-epoch epoch)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-hash-control-advances-the-owned-word-and-page-cursor
     :svtv-spec-thmname fq468-kv-guard-hash-control-algebra :eliminate-override-vars :all :rule-classes nil)))
