(in-package "SV")

(include-book "kv-persisted-owner" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
(local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(make-event
 '(def-svtv-generalized-thm fq468-kv-noncommit-prefix-algebra
    :svtv fq468-kv-persisted-owner-ports :svtv-spec fq468-kv-persisted-owner-spec
    :input-vars () :spec-override-vars () :override-vars (phase prefix)
    :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1)
                            (clear-low 0) (clear-rise 0) (valid-low 0) (valid-rise 0)
                            (terminal-low 0) (terminal-rise 0))
    :unsigned-byte-hyps t :hyp (< phase 8)
    :output-vars (next-prefix)
    :concl (equal next-prefix prefix)))
(make-event
 '(def-svtv-to-fsm-thm fq468-g50-healthy-noncommit-cache-clock-retains-all-six-prefix-registers
    :svtv-spec-thmname fq468-kv-noncommit-prefix-algebra
    :eliminate-override-vars :all :rule-classes nil))

(defund fq468-kv-noncommit-prefix-clock (k envs outs)
  (let* ((rise (+ 1 k))
         (after (+ 2 k))
         (phase (fq468-kv-persisted-owner-pin 'phase-seen k outs)))
    (and (fq468-clock (fq468-kv-persisted-owner-ports-fsm-constraints) k envs outs)
         (equal (fq468-kv-persisted-owner-pin 'reset-low-seen k outs) 1)
         (equal (fq468-kv-persisted-owner-pin 'reset-rise-seen rise outs) 1)
         (equal (fq468-kv-persisted-owner-pin 'reset-after-seen after outs) 1)
         (equal (fq468-kv-persisted-owner-pin 'clear-low-seen k outs) 0)
         (equal (fq468-kv-persisted-owner-pin 'clear-rise-seen rise outs) 0)
         (equal (fq468-kv-persisted-owner-pin 'valid-low-seen k outs) 0)
         (equal (fq468-kv-persisted-owner-pin 'valid-rise-seen rise outs) 0)
         (equal (fq468-kv-persisted-owner-pin 'terminal-low-seen k outs) 0)
         (equal (fq468-kv-persisted-owner-pin 'terminal-rise-seen rise outs) 0)
         (unsigned-byte-p 3 phase)
         (unsigned-byte-p 72 (fq468-kv-persisted-owner-pin 'prefix-seen k outs)))))

(defthm fq468-g50-qualified-noncommit-cache-clock-retains-the-physical-prefix-array
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-kv-noncommit-prefix-clock k envs outs)
             (equal (fq468-kv-persisted-owner-pin 'prefix-seen (+ 2 k) outs)
                    (fq468-kv-persisted-owner-pin 'prefix-seen k outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-healthy-noncommit-cache-clock-retains-all-six-prefix-registers
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-kv-noncommit-prefix-clock fq468-kv-persisted-owner-pin
                            fq468-frame-buffer-pin fq468-clock fq468-outputs
                            unsigned-byte-p acl2::integer-range-p)
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take lhprobe-constraintlist-overridemux-eval
                            svex-envlists-ovtestsimilar (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-kv-noncommit-prefix-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-kv-noncommit-prefix-clock k envs outs)
         (fq468-kv-noncommit-prefix-window (1- n) (+ 2 k) envs outs))))

(defthm fq468-g50-noncommit-cache-prefix-array-persists-across-the-qualified-history
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp n) (natp k) (fq468-kv-noncommit-prefix-window n k envs outs))
             (equal (fq468-kv-persisted-owner-pin 'prefix-seen (+ k (* 2 n)) outs)
                    (fq468-kv-persisted-owner-pin 'prefix-seen k outs))))
  :hints (("Goal"
           :induct (fq468-kv-noncommit-prefix-window n k envs (fq468-outputs envs initst))
           :in-theory (disable (tau-system) fq468-outputs fq468-kv-noncommit-prefix-clock fq468-kv-persisted-owner-pin)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq468-g50-qualified-noncommit-cache-clock-retains-the-physical-prefix-array
           :do-not-induct t))
  :rule-classes nil)
