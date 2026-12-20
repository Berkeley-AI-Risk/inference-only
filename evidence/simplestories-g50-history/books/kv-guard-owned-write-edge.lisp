(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defund fq468-kv-guard-owned-write-next-state (phase ready complete chunk head word)
  (case phase
    (1 (if (equal ready 1) 2 1))
    (2 (if (equal complete 1) 3 2))
    (3 (if (equal chunk 7)
           (if (and (equal head 1) (equal word 8)) 10 4)
         3))
    (otherwise phase)))

(defund fq468-kv-guard-owned-write-next-chunk (phase complete chunk)
  (cond ((and (equal phase 2) (equal complete 1)) 0)
        ((equal phase 3) (if (equal chunk 7) 0 (+ 1 chunk)))
        (t chunk)))

(defmacro fq468-define-kv-guard-owned-write-ports ()
  (let ((p "u_machine.u_kv_integrity."))
    `(defsvtv$ fq468-kv-guard-owned-write-ports :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low :inputs (("core_clk_i" 0) ("reset_n_i" 1 :hold 2))
         :overrides
         ((,(concatenate 'string p "clear_i") clear-low :cond clear-l-c :output clear-low-seen)
          (,(concatenate 'string p "terminal_now") terminal-low :cond term-l-c :output terminal-low-seen)
          (,(concatenate 'string p "write_fire") write-fire :cond wf-c :output write-fire-seen)
          (,(concatenate 'string p "aborted_q") aborted :cond abort-c :output aborted-seen)
          (,(concatenate 'string p "state_q") phase :cond phase-c :output phase-seen)
          (,(concatenate 'string p "owner_q") owner :cond owner-c :output owner-seen)
          (,(concatenate 'string p "layer_q") layer :cond layer-c :output layer-seen)
          (,(concatenate 'string p "position_q") position :cond position-c :output position-seen)
          (,(concatenate 'string p "head_q") head :cond head-c :output head-seen)
          (,(concatenate 'string p "row_word_q") word :cond word-c :output word-seen)
          (,(concatenate 'string p "word_q") data :cond data-c :output data-seen)
          (,(concatenate 'string p "chunk_q") chunk :cond chunk-c :output chunk-seen)
          (,(concatenate 'string p "m_wr_ready") ready :cond ready-c :output ready-seen)
          (,(concatenate 'string p "m_wr_cpl_valid") complete :cond cpl-c :output complete-seen))
         :outputs
         ((,(concatenate 'string p "m_wr_cpl_ready") completion-ready)
          (,(concatenate 'string p "s_wr_cpl_valid") upstream-completion)))
        (:label rise :inputs (("core_clk_i" 1))
         :overrides
         ((,(concatenate 'string p "clear_i") clear-rise :cond clear-r-c :output clear-rise-seen)
          (,(concatenate 'string p "terminal_now") terminal-rise :cond term-r-c :output terminal-rise-seen)
          (,(concatenate 'string p "write_fire") write-fire-rise :cond wf-r-c :output write-fire-rise-seen)
          (,(concatenate 'string p "m_wr_ready") ready-rise :cond ready-r-c :output ready-rise-seen)
          (,(concatenate 'string p "m_wr_cpl_valid") complete-rise :cond cpl-r-c :output complete-rise-seen)))
        (:label after :inputs (("core_clk_i" 0) ("reset_n_i" 1))
         :outputs
         ((,(concatenate 'string p "state_q") next-phase)
          (,(concatenate 'string p "owner_q") next-owner)
          (,(concatenate 'string p "aborted_q") next-aborted)
          (,(concatenate 'string p "layer_q") next-layer)
          (,(concatenate 'string p "position_q") next-position)
          (,(concatenate 'string p "head_q") next-head)
          (,(concatenate 'string p "row_word_q") next-word)
          (,(concatenate 'string p "word_q") next-data)
          (,(concatenate 'string p "chunk_q") next-chunk)))))))

(fq468-define-kv-guard-owned-write-ports)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-kv-guard-owned-write-data)
 (make-event
  '(def-svtv-refinement fq468-kv-guard-owned-write-ports fq468-kv-guard-owned-write-data
     :svtv-spec fq468-kv-guard-owned-write-spec :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-kv-guard-owned-write-algebra
     :svtv fq468-kv-guard-owned-write-ports :svtv-spec fq468-kv-guard-owned-write-spec
     :input-vars () :spec-override-vars ()
     :override-vars (phase layer position head word data chunk ready complete)
     :override-var-bindings ((clear-low 0) (clear-rise 0) (terminal-low 0) (terminal-rise 0)
                             (aborted 0) (owner 1) (write-fire 0) (write-fire-rise 0)
                             (ready-rise ready) (complete-rise complete))
     :unsigned-byte-hyps t
     :output-vars (completion-ready upstream-completion next-phase next-owner next-aborted
                   next-layer next-position next-head next-word next-data next-chunk)
     :hyp (or (equal phase 1) (equal phase 2) (equal phase 3))
     :enable (fq468-kv-guard-owned-write-next-state fq468-kv-guard-owned-write-next-chunk)
     :concl
     (and (equal completion-ready (if (equal phase 2) 1 0))
          (equal upstream-completion 0)
          (equal next-phase (fq468-kv-guard-owned-write-next-state phase ready complete chunk head word))
          (equal next-chunk (fq468-kv-guard-owned-write-next-chunk phase complete chunk))
          (equal next-owner 1) (equal next-aborted 0)
          (equal next-layer layer) (equal next-position position)
          (equal next-head head) (equal next-word word) (equal next-data data))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-kv-guard-keeps-the-owned-word-through-issue-completion-and-store
     :svtv-spec-thmname fq468-kv-guard-owned-write-algebra
     :eliminate-override-vars :all :rule-classes nil)))
