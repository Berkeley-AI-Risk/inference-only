(in-package "SV")

(include-book "terminal-layer-five-shell-edge" :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))

; Only ST_LAYER_COMMIT can advance the position during a busy STEP.
; Prove the register equation even if a fault also changes the phase.
; The strict bound on the old position precludes 12-bit wraparound.
(encapsulate nil
 (local (defattach fgl::fgl-satlink-config hc-checked-solver))
 (local (value-triple (acl2::tshell-ensure)))
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-generalized-thm fq672-busy-replay-position-update
     :svtv fq468-terminal-layer-five-shell-ports
     :svtv-spec fq468-terminal-layer-five-shell-spec
     :input-vars () :spec-override-vars ()
     :override-vars (phase fail busy prefixes position tape)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                             (clear 0) (clear-rise 0))
     :unsigned-byte-hyps t :output-vars (next-position)
     :hyp (and (<= 1 phase) (<= phase 20) (< position tape))
     :concl (let ((advance (and (equal phase 10) (equal fail 0)
                                (equal busy 0) (equal prefixes 1)
                                (< (+ 1 position) tape))))
              (and (equal next-position (if advance (+ 1 position) position))
                   (< next-position tape)))
     :lemma-args (:rule-classes nil) :rule-classes nil))
 (make-event
  '(def-svtv-to-fsm-thm fq672-g50-busy-replay-position-update
     :svtv-spec-thmname fq672-busy-replay-position-update
     :eliminate-override-vars :all :rule-classes nil)))
