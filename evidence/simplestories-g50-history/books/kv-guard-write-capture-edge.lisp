(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-kv-guard-write-capture-ports ()
  (let ((p "u_machine.u_kv_integrity."))
    `(defsvtv$ fq468-kv-guard-write-capture-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0) ("reset_n_i" 1 :hold 2))
         :overrides
         ((,(concatenate 'string p "clear_i") clear-low :cond clear-l-c :output clear-low-seen)
          (,(concatenate 'string p "terminal_now") terminal-low :cond term-l-c :output terminal-low-seen)
          (,(concatenate 'string p "aborted_q") aborted :cond abort-c :output aborted-seen)
          (,(concatenate 'string p "state_q") guard-state :cond st-c :output state-seen)
          (,(concatenate 'string p "owner_q") guard-owner :cond owner-c :output owner-seen)
          (,(concatenate 'string p "write_fire") fire :cond fire-c :output fire-seen)
          (,(concatenate 'string p "read_fire") read-fire :cond rf-c :output read-fire-seen)
          (,(concatenate 'string p "wr_legal") legal :cond legal-c :output legal-seen)
          (,(concatenate 'string p "s_wr_layer") layer :cond layer-c :output layer-seen)
          (,(concatenate 'string p "s_wr_position") position :cond position-c :output position-seen)
          (,(concatenate 'string p "s_wr_head") head :cond head-c :output head-seen)
          (,(concatenate 'string p "s_wr_word") word :cond word-c :output word-seen)
          (,(concatenate 'string p "s_wr_data") data :cond data-c :output data-seen)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides
         ((,(concatenate 'string p "clear_i") clear-rise :cond clear-r-c :output clear-rise-seen)
          (,(concatenate 'string p "terminal_now") terminal-rise :cond term-r-c :output terminal-rise-seen)
          (,(concatenate 'string p "write_fire") fire-rise :cond fire-r-c :output fire-rise-seen)
          (,(concatenate 'string p "wr_legal") legal-rise :cond legal-r-c :output legal-rise-seen)
          (,(concatenate 'string p "s_wr_layer") layer-rise :cond layer-r-c :output layer-rise-seen)
          (,(concatenate 'string p "s_wr_position") position-rise :cond position-r-c :output position-rise-seen)
          (,(concatenate 'string p "s_wr_head") head-rise :cond head-r-c :output head-rise-seen)
          (,(concatenate 'string p "s_wr_word") word-rise :cond word-r-c :output word-rise-seen)
          (,(concatenate 'string p "s_wr_data") data-rise :cond data-r-c :output data-rise-seen)))
        (:label after :inputs (("core_clk_i" 0) ("reset_n_i" 1))
         :outputs
         ((,(concatenate 'string p "state_q") next-state)
          (,(concatenate 'string p "owner_q") next-owner)
          (,(concatenate 'string p "aborted_q") next-aborted)
          (,(concatenate 'string p "layer_q") next-layer)
          (,(concatenate 'string p "position_q") next-position)
          (,(concatenate 'string p "head_q") next-head)
          (,(concatenate 'string p "row_word_q") next-word)
          (,(concatenate 'string p "word_q") next-data)))))))

(fq468-define-kv-guard-write-capture-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-kv-guard-write-capture-data)
 (make-event
  '(def-svtv-refinement fq468-kv-guard-write-capture-ports fq468-kv-guard-write-capture-data
     :svtv-spec fq468-kv-guard-write-capture-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-kv-guard-write-capture-algebra
     :svtv fq468-kv-guard-write-capture-ports :svtv-spec fq468-kv-guard-write-capture-spec
     :input-vars () :spec-override-vars () :override-vars (layer position head word data)
     :override-var-bindings ((clear-low 0) (clear-rise 0) (terminal-low 0) (terminal-rise 0)
                             (guard-state 0) (guard-owner 0) (aborted 0)
                             (fire 1) (fire-rise 1) (read-fire 0) (legal 1) (legal-rise 1)
                             (layer-rise layer) (position-rise position) (head-rise head)
                             (word-rise word) (data-rise data))
     :unsigned-byte-hyps t
     :output-vars (next-state next-owner next-aborted next-layer next-position next-head next-word next-data)
     :hyp (< head 2)
     :concl
     (and (equal next-state 1) (equal next-owner 1) (equal next-aborted 0)
          (equal next-layer layer) (equal next-position position)
          (equal next-head head) (equal next-word word) (equal next-data data))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-guard-latches-a-legal-write-record-and-owns-the-request
     :svtv-spec-thmname fq468-kv-guard-write-capture-algebra
     :eliminate-override-vars :all :rule-classes nil)))
