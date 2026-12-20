(in-package "SV")

(include-book "embedding-width-adapter-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-embedding-beat-buffer-view ()
  (let ((path "u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.u_weight_beat_register."))
    `(defsvtv$ fq468-embedding-beat-buffer :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low
         :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string path "reset_n") reset :cond reset-test :output reset-seen)
          (,(concatenate 'string path "valid_q") buffered :cond buffered-test :output buffered-seen)
          (,(concatenate 'string path "data_q") saved :cond saved-test :output saved-seen)
          (,(concatenate 'string path "push") push :cond push-test :output push-seen)
          (,(concatenate 'string path "pop") pop :cond pop-test :output pop-seen)
          (,(concatenate 'string path "in_data_i") word :cond word-test :output word-seen))
         :outputs
         ((,(concatenate 'string path "in_ready_o") input-ready)
          (,(concatenate 'string path "out_valid_o") output-valid)
          (,(concatenate 'string path "out_data_o") output-word)))
        (:label rise
         :inputs (("core_clk_i" 1))
         :overrides
         ((,(concatenate 'string path "reset_n") rise-reset :cond rise-reset-test :output rise-reset-seen)
          (,(concatenate 'string path "push") rise-push :cond rise-push-test :output rise-push-seen)
          (,(concatenate 'string path "pop") rise-pop :cond rise-pop-test :output rise-pop-seen)
          (,(concatenate 'string path "in_data_i") rise-word :cond rise-word-test :output rise-word-seen)))
        (:label after
         :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string path "reset_n") after-reset :cond after-reset-test :output after-reset-seen))
         :outputs
         ((,(concatenate 'string path "valid_q") next-valid)
          (,(concatenate 'string path "data_q") next-word)))))))

(fq468-define-embedding-beat-buffer-view)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-embedding-beat-buffer-data)
 (make-event
  '(def-svtv-refinement fq468-embedding-beat-buffer fq468-embedding-beat-buffer-data
    :svtv-spec fq468-embedding-beat-buffer-spec :inclusive-overridekeys t
    :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-embedding-beat-buffer-install-algebra
    :svtv fq468-embedding-beat-buffer :svtv-spec fq468-embedding-beat-buffer-spec
    :input-vars () :spec-override-vars () :override-vars (word)
    :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1) (push 1) (rise-push 1) (rise-word word))
    :unsigned-byte-hyps t :output-vars (next-valid next-word)
    :concl (and (equal next-valid 1) (equal next-word word))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-registered-embedding-beat-captures-the-accepted-adapter-word
    :svtv-spec-thmname fq468-embedding-beat-buffer-install-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-embedding-beat-buffer-hold-algebra
    :svtv fq468-embedding-beat-buffer :svtv-spec fq468-embedding-beat-buffer-spec
    :input-vars () :spec-override-vars () :override-vars (saved)
    :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1) (buffered 1)
                            (push 0) (rise-push 0) (pop 0) (rise-pop 0))
    :unsigned-byte-hyps t :output-vars (input-ready output-valid output-word next-valid next-word)
    :concl (and (equal input-ready 0) (equal output-valid 1) (equal output-word saved)
                (equal next-valid 1) (equal next-word saved))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-registered-embedding-beat-retains-valid-data-until-consumed
    :svtv-spec-thmname fq468-embedding-beat-buffer-hold-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-embedding-beat-buffer-invalidate-algebra
    :svtv fq468-embedding-beat-buffer :svtv-spec fq468-embedding-beat-buffer-spec
    :input-vars () :spec-override-vars () :override-vars ()
    :override-var-bindings ((reset 0) (rise-reset 0) (after-reset 0))
    :unsigned-byte-hyps t :output-vars (next-valid)
    :concl (equal next-valid 0)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-registered-embedding-beat-reset-clears-validity
    :svtv-spec-thmname fq468-embedding-beat-buffer-invalidate-algebra
    :eliminate-override-vars :all :rule-classes nil)))
