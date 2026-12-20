(in-package "SV")

(include-book "embedding-group-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defmacro fq468-define-width-adapter-view ()
  (let ((path "u_machine.u_machine.u_token_shell.u_fixed_embedding.u_tied_group_reader.u_width_adapter."))
    `(defsvtv$ fq468-embedding-width-adapter :design *g50-board-design*
       :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
       :stages
       ((:label low
         :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string path "reset_n") reset :cond reset-test :output reset-seen)
          (,(concatenate 'string path "phase") phase :cond phase-test :output phase-seen)
          (,(concatenate 'string path "low_word") low-word :cond low-word-test :output low-word-seen)
          (,(concatenate 'string path "middle_word") middle :cond middle-test :output middle-seen)
          (,(concatenate 'string path "shared_half_word") shared :cond shared-test :output shared-seen)
          (,(concatenate 'string path "ddr_word_valid") valid :cond valid-test :output valid-seen)
          (,(concatenate 'string path "ddr_word_data") word :cond word-test :output word-seen)
          (,(concatenate 'string path "weight_ready") ready :cond ready-test :output ready-seen)
          (,(concatenate 'string path "input_transfer") take-word :cond take-test :output take-word-seen))
         :outputs
         ((,(concatenate 'string path "ddr_word_ready") ddr-ready)
          (,(concatenate 'string path "weight_valid") beat-valid)
          (,(concatenate 'string path "weight_data") beat)
          (,(concatenate 'string path "pair_boundary") boundary)))
        (:label rise
         :inputs (("core_clk_i" 1))
         :overrides
         ((,(concatenate 'string path "reset_n") rise-reset :cond rise-reset-test :output rise-reset-seen)
          (,(concatenate 'string path "input_transfer") rise-take :cond rise-take-test :output rise-take-seen)
          (,(concatenate 'string path "ddr_word_data") rise-word :cond rise-word-test :output rise-word-seen)))
        (:label after
         :inputs (("core_clk_i" 0))
         :overrides
         ((,(concatenate 'string path "reset_n") after-reset :cond after-reset-test :output after-reset-seen))
         :outputs
         ((,(concatenate 'string path "phase") next-phase)
          (,(concatenate 'string path "low_word") next-low-word)
          (,(concatenate 'string path "middle_word") next-middle)
          (,(concatenate 'string path "shared_half_word") next-shared)))))))

(fq468-define-width-adapter-view)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (def-svtv-data-export fq468-embedding-width-adapter-data)
 (make-event
  '(def-svtv-refinement fq468-embedding-width-adapter fq468-embedding-width-adapter-data
    :svtv-spec fq468-embedding-width-adapter-spec :inclusive-overridekeys t
    :fsm g50-candidate-board-fsm))
 (make-event
  '(def-svtv-generalized-thm fq468-embedding-width-adapter-ports-algebra
    :svtv fq468-embedding-width-adapter :svtv-spec fq468-embedding-width-adapter-spec
    :input-vars () :spec-override-vars () :override-vars (phase valid word ready low-word middle shared)
    :unsigned-byte-hyps t :output-vars (ddr-ready take-word-seen beat-valid beat boundary)
    :hyp (<= phase 4)
    :concl
    (let* ((beat-phase (or (equal phase 2) (equal phase 4)))
           (open (or (not beat-phase) (equal ready 1))))
      (and (equal ddr-ready (if open 1 0))
           (equal take-word-seen (if (and open (equal valid 1)) 1 0))
           (equal beat-valid (if beat-phase valid 0))
           (equal beat (cond ((equal phase 2) (logapp 256 low-word (logapp 256 middle (loghead 128 word))))
                             ((equal phase 4) (logapp 128 shared (logapp 256 middle word)))
                             (t 0)))
           (equal boundary (if (equal phase 0) 1 0))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-width-adapter-offers-the-physical-even-and-odd-beats
    :svtv-spec-thmname fq468-embedding-width-adapter-ports-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-embedding-width-adapter-step-algebra
    :svtv fq468-embedding-width-adapter :svtv-spec fq468-embedding-width-adapter-spec
    :input-vars () :spec-override-vars () :override-vars (phase take-word word low-word middle shared)
    :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1) (rise-take take-word) (rise-word word))
    :unsigned-byte-hyps t :output-vars (next-phase next-low-word next-middle next-shared)
    :hyp (<= phase 4)
    :concl
    (let ((take (equal take-word 1)))
      (and (equal next-phase (if take (if (equal phase 4) 0 (+ 1 phase)) phase))
           (equal next-low-word (if (and take (equal phase 0)) word low-word))
           (equal next-middle (if (and take (or (equal phase 1) (equal phase 3))) word middle))
           (equal next-shared (if (and take (equal phase 2)) (logtail 128 word) shared))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-width-adapter-captures-only-accepted-words-and-holds-on-stalls
    :svtv-spec-thmname fq468-embedding-width-adapter-step-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-embedding-width-adapter-reset-algebra
    :svtv fq468-embedding-width-adapter :svtv-spec fq468-embedding-width-adapter-spec
    :input-vars () :spec-override-vars () :override-vars ()
    :override-var-bindings ((reset 0) (rise-reset 0) (after-reset 0))
    :unsigned-byte-hyps t :output-vars (next-phase next-low-word next-middle next-shared)
    :concl (and (equal next-phase 0) (equal next-low-word 0) (equal next-middle 0) (equal next-shared 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-width-adapter-reset-starts-at-a-five-word-boundary
    :svtv-spec-thmname fq468-embedding-width-adapter-reset-algebra
    :eliminate-override-vars :all :rule-classes nil)))
