(in-package "SV")

(include-book "layer-successor-kv-commit-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "layer-successor-kv-commit" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
(local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(make-event
 '(def-svtv-generalized-thm fq468-terminal-idle-cache-prefix-algebra
    :svtv fq468-successor-kv-commit-ports :svtv-spec fq468-successor-kv-commit-spec
    :input-vars () :spec-override-vars () :override-vars (prefix-memory)
    :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1) (clear-low 0) (clear-rise 0)
                            (terminal-low 0) (terminal-rise 0) (locked 1) (fault 0)
                            (upstream 0) (endpoint 0) (phase 0) (valid 0) (attention 0))
    :unsigned-byte-hyps t
    :output-vars (prefixes next-prefixes)
    :concl (equal next-prefixes prefixes)))
(make-event
 '(def-svtv-to-fsm-thm fq468-g50-idle-cache-keeps-all-six-visible-committed-prefixes
    :svtv-spec-thmname fq468-terminal-idle-cache-prefix-algebra
    :eliminate-override-vars :all :rule-classes nil))

(defund fq468-terminal-idle-cache-prefix-clock (k envs outs)
  (let ((rise (+ 1 k)) (after (+ 2 k)))
    (and (fq468-clock (fq468-successor-kv-commit-ports-fsm-constraints) k envs outs)
         (equal (fq468-successor-kv-pin 'reset-low-seen k outs) 1)
         (equal (fq468-successor-kv-pin 'reset-rise-seen rise outs) 1)
         (equal (fq468-successor-kv-pin 'reset-after-seen after outs) 1)
         (equal (fq468-successor-kv-pin 'clear-low-seen k outs) 0)
         (equal (fq468-successor-kv-pin 'clear-rise-seen rise outs) 0)
         (equal (fq468-successor-kv-pin 'terminal-low-seen k outs) 0)
         (equal (fq468-successor-kv-pin 'terminal-rise-seen rise outs) 0)
         (equal (fq468-successor-kv-pin 'lock-seen k outs) 1)
         (equal (fq468-successor-kv-pin 'fault-seen k outs) 0)
         (equal (fq468-successor-kv-pin 'upstream-seen k outs) 0)
         (equal (fq468-successor-kv-pin 'endpoint-seen k outs) 0)
         (equal (fq468-successor-kv-pin 'phase-seen k outs) 0)
         (equal (fq468-successor-kv-pin 'valid-seen k outs) 0)
         (equal (fq468-successor-kv-pin 'attention-seen k outs) 0)
         (unsigned-byte-p 72 (fq468-successor-kv-pin 'prefix-memory-seen k outs)))))

(local (defthm fq468-terminal-cache-prefix-next-and-current-observers-coincide
  (equal (fq468-successor-kv-pin 'next-prefixes k outs)
         (fq468-successor-kv-pin 'prefixes k outs))
  :hints (("Goal" :in-theory (enable fq468-successor-kv-pin fq468-frame-buffer-pin
                                     (:e fq468-successor-kv-commit-ports-fsm-output-map))))))

(local (defthm fq468-terminal-idle-cache-clock-preserves-the-published-value
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-terminal-idle-cache-prefix-clock k envs outs)
             (equal (fq468-successor-kv-pin 'prefixes (+ 2 k) outs)
                    (fq468-successor-kv-pin 'prefixes k outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-idle-cache-keeps-all-six-visible-committed-prefixes
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-terminal-idle-cache-prefix-clock fq468-successor-kv-pin
                            fq468-frame-buffer-pin fq468-clock fq468-outputs)
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take unsigned-byte-p lhprobe-constraintlist-overridemux-eval
                            svex-envlists-ovtestsimilar (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil))

(defun fq468-terminal-idle-cache-prefix-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-terminal-idle-cache-prefix-clock k envs outs)
         (fq468-terminal-idle-cache-prefix-window (1- n) (+ 2 k) envs outs))))

(defthm fq468-g50-terminal-commit-prefixes-survive-the-qualified-idle-clocks
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp n) (natp k) (fq468-terminal-idle-cache-prefix-window n k envs outs))
             (equal (fq468-successor-kv-pin 'prefixes (+ k (* 2 n)) outs)
                    (fq468-successor-kv-pin 'prefixes k outs))))
  :hints (("Goal"
           :induct (fq468-terminal-idle-cache-prefix-window n k envs (fq468-outputs envs initst))
           :in-theory (disable (tau-system) fq468-outputs fq468-terminal-idle-cache-prefix-clock
                               fq468-successor-kv-pin)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq468-terminal-idle-cache-clock-preserves-the-published-value
           :do-not-induct t))
  :rule-classes nil)
