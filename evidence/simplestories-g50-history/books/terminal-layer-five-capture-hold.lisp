(in-package "SV")

(include-book "terminal-layer-five-shell-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-layer-five-capture-prefix" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-layer-five-stream-contacts" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-generalized-thm fq468-layer-five-captured-exponent-hold-algebra
     :svtv fq468-terminal-layer-five-shell-ports :svtv-spec fq468-terminal-layer-five-shell-spec
     :input-vars () :spec-override-vars () :override-vars (phase code)
     :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1))
     :unsigned-byte-hyps t :hyp (not (equal phase 8))
     :output-vars (next-code) :concl (equal next-code code)))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-shell-layer-five-exponent-holds-outside-layer-capture
     :svtv-spec-thmname fq468-layer-five-captured-exponent-hold-algebra
     :eliminate-override-vars :all :rule-classes nil)))

(defund fq468-terminal-layer-five-capture-hold-clock (k envs outs)
  (let ((phase (fq468-terminal-layer-five-shell-pin 'phase-seen k outs)))
    (and (fq468-clock (fq468-terminal-layer-five-shell-ports-fsm-constraints) k envs outs)
         (equal (fq468-terminal-layer-five-shell-pin 'reset-low-seen k outs) 1)
         (equal (fq468-terminal-layer-five-shell-pin 'reset-rise-seen (+ 1 k) outs) 1)
         (equal (fq468-terminal-layer-five-shell-pin 'reset-after-seen (+ 2 k) outs) 1)
         (unsigned-byte-p 5 phase) (not (equal phase 8))
         (fq468-layer-five-capture-memory-clock k envs outs))))

(local (defthm fq468-terminal-layer-five-hold-clock-closes-the-store-and-keeps-the-code
  (let* ((outs (fq468-outputs envs initst))
         (before (fq468-terminal-layer-five-shell-pin 'code-seen k outs)))
    (implies (and (fq468-terminal-layer-five-capture-hold-clock k envs outs) (unsigned-byte-p 8 before))
             (and (equal (fq468-layer-five-capture-memory-pin 'write-seen k outs) 0)
                  (equal (fq468-terminal-layer-five-shell-pin 'code-seen (+ 2 k) outs) before))))
  :hints (("Goal"
           :use ((:instance fq468-g50-shell-layer-five-exponent-holds-outside-layer-capture
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-g50-final-rms-relay-closes-writes-outside-layer-results
                   (base-cycle k)))
           :in-theory (e/d (fq468-terminal-layer-five-capture-hold-clock fq468-layer-five-capture-memory-clock
                            fq468-g50-final-rms-relay-clock fq468-layer-five-capture-memory-pin
                            fq468-terminal-layer-five-shell-pin fq468-frame-buffer-pin fq468-projection-tile-pin
                            fq468-clock fq468-outputs)
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            unsigned-byte-p nth nthcdr take 4vec->upper 4vec->lower
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil))

(defun fq468-terminal-layer-five-capture-hold-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-terminal-layer-five-capture-hold-clock k envs outs)
         (fq468-terminal-layer-five-capture-hold-window (1- n) (+ 2 k) envs outs))))

(defthm fq468-g50-layer-five-capture-retains-the-frame-and-code-through-the-terminal-commit
  (let* ((outs (fq468-outputs envs initst))
         (end (+ k (* 2 n))))
    (implies (and (natp n) (natp k) (unsigned-byte-p 8 code)
                  (fq468-terminal-layer-five-capture-hold-window n k envs outs)
                  (fq468-g50-layer-five-resident-frame 256 k frame outs)
                  (equal (fq468-terminal-layer-five-shell-pin 'code-seen k outs) code))
             (and (fq468-g50-layer-five-resident-frame 256 end frame outs)
                  (equal (fq468-terminal-layer-five-shell-pin 'code-seen end outs) code))))
  :hints (("Goal"
           :induct (fq468-terminal-layer-five-capture-hold-window n k envs (fq468-outputs envs initst))
           :in-theory (disable (tau-system) fq468-outputs fq468-terminal-layer-five-capture-hold-clock
                               fq468-terminal-layer-five-shell-pin fq468-layer-five-capture-memory-pin
                               fq468-layer-five-capture-memory-clock
                               fq468-g50-layer-five-resident-frame (:e fq468-g50-layer-five-resident-frame)
                               unsigned-byte-p)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (fq468-terminal-layer-five-hold-clock-closes-the-store-and-keeps-the-code
                 (:instance fq468-g50-layer-five-capture-keeps-the-earlier-physical-prefix (count 256)))
           :in-theory (e/d (fq468-terminal-layer-five-capture-hold-clock fq468-outputs)
                           ((tau-system) fsm-eval g50-candidate-board-fsm fq468-clock
                            fq468-terminal-layer-five-shell-pin fq468-layer-five-capture-memory-pin
                            fq468-layer-five-capture-memory-clock fq468-g50-layer-five-resident-frame
                            (:e fq468-g50-layer-five-resident-frame) unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)
