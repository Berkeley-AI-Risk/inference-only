(in-package "SV")

(include-book "embedding-current-epoch-header" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "shell-layer-ingress-samples" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
(local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(make-event
 '(def-svtv-generalized-thm fq468-shell-replay-position-holds-during-embedding-algebra
    :svtv fq468-shell-prefix-admission-ports :svtv-spec fq468-shell-prefix-admission-spec
    :input-vars () :spec-override-vars () :override-vars (phase position)
    :override-var-bindings ((reset-low 1) (reset-rise 1) (reset-after 1) (clear-low 0) (clear-rise 0))
    :unsigned-byte-hyps t :output-vars (next-position)
    :hyp (and (<= 1 phase) (<= phase 4))
    :concl (equal next-position position)))

(make-event
 '(def-svtv-to-fsm-thm fq468-g50-tape-read-and-embedding-phases-retain-the-replay-position
    :svtv-spec-thmname fq468-shell-replay-position-holds-during-embedding-algebra
    :eliminate-override-vars :all :rule-classes nil))

(defund fq468-shell-replay-position-hold-clock (k envs outs)
  (let ((phase (fq468-shell-prefix-pin 'phase-seen k outs)))
    (and (fq468-clock (fq468-shell-prefix-admission-ports-fsm-constraints) k envs outs)
         (equal (fq468-shell-prefix-pin 'reset-low-seen k outs) 1)
         (equal (fq468-shell-prefix-pin 'reset-rise-seen (+ 1 k) outs) 1)
         (equal (fq468-shell-prefix-pin 'reset-after-seen (+ 2 k) outs) 1)
         (equal (fq468-shell-prefix-pin 'clear-low-seen k outs) 0)
         (equal (fq468-shell-prefix-pin 'clear-rise-seen (+ 1 k) outs) 0)
         (unsigned-byte-p 5 phase) (<= 1 phase) (<= phase 4))))

(defun fq468-shell-replay-position-hold-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-shell-replay-position-hold-clock k envs outs)
         (fq468-shell-replay-position-hold-window (1- n) (+ 2 k) envs outs))))

(local (defthm fq468-shell-and-ingress-observe-the-same-replay-position
  (and (equal (fq468-shell-prefix-pin 'next-position k outs)
              (fq468-shell-prefix-pin 'position-seen k outs))
       (equal (fq468-tape-pin 'position-seen k outs)
              (fq468-shell-prefix-pin 'position-seen k outs))
       (equal (fq468-shell-layer-ingress-pin 'position-seen k outs)
              (fq468-shell-prefix-pin 'position-seen k outs)))
  :hints (("Goal"
           :in-theory (e/d (fq468-shell-prefix-pin fq468-tape-pin fq468-shell-layer-ingress-pin
                            fq468-frame-buffer-pin (:e fq468-shell-prefix-admission-ports-fsm-output-map)
                            (:e fq468-first-tape-edge-fsm-output-map)
                            (:e fq468-shell-layer-ingress-wires-fsm-output-map))
                           (lhs-eval-zx lhs-eval-zx-of-cons nth))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-qualified-embedding-clock-retains-the-position
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-shell-replay-position-hold-clock k envs outs)
                  (unsigned-byte-p 12 (fq468-shell-prefix-pin 'position-seen k outs)))
             (equal (fq468-shell-prefix-pin 'position-seen (+ 2 k) outs)
                    (fq468-shell-prefix-pin 'position-seen k outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-tape-read-and-embedding-phases-retain-the-replay-position
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-shell-and-ingress-observe-the-same-replay-position
                   (k (+ 2 k)) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-shell-replay-position-hold-clock fq468-shell-prefix-pin fq468-clock fq468-outputs)
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take unsigned-byte-p lhprobe-constraintlist-overridemux-eval
                            svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-replay-position-persists-through-the-qualified-embedding-clocks
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (unsigned-byte-p 12 (fq468-shell-prefix-pin 'position-seen k outs))
                  (fq468-shell-replay-position-hold-window n k envs outs))
             (equal (fq468-shell-prefix-pin 'position-seen (fq468-after-clocks n k) outs)
                    (fq468-shell-prefix-pin 'position-seen k outs))))
  :hints (("Goal"
           :induct (fq468-after-clocks n k)
           :in-theory (e/d (fq468-after-clocks)
                           ((tau-system) fq468-outputs fq468-frame-buffer-sample-offset-is-linear
                            fq468-shell-replay-position-hold-clock fq468-shell-prefix-pin unsigned-byte-p))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use fq468-qualified-embedding-clock-retains-the-position :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-owned-replay-step-has-an-eleven-bit-embedding-position
  (implies (fq468-shell-prefix-replay-step-clock step envs outs)
           (unsigned-byte-p 11 (fq468-shell-prefix-pin 'committed-seen step outs)))
  :hints (("Goal"
           :in-theory (e/d (fq468-shell-prefix-replay-step-clock unsigned-byte-p acl2::integer-range-p)
                           ((tau-system) fq468-shell-prefix-pin fq468-clock fq468-terminal-prefixes-match))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-post-clear-step-carries-its-current-tape-position-to-the-layer-offer
  (let* ((outs (fq468-outputs envs initst))
         (epoch (+ 2 (+ 2 clear (* 2 drain-stalls))))
         (step (+ epoch (* 2 wait)))
         (read (+ 2 step))
         (offer (fq468-after-clocks hold-clocks read))
         (position (fq468-shell-prefix-pin 'committed-seen step outs)))
    (implies (and (fq468-embedding-post-clear-start-window clear drain-stalls wait embedding-stalls envs outs)
                  (fq468-shell-replay-position-hold-window hold-clocks read envs outs))
             (and (unsigned-byte-p 11 position)
                  (equal (fq468-shell-layer-ingress-pin 'position-seen offer outs) position))))
  :hints (("Goal"
           :use ((:instance fq468-g50-public-step-enters-replay-at-the-actual-committed-prefix
                   (k (+ (+ 2 (+ 2 clear (* 2 drain-stalls))) (* 2 wait))))
                 (:instance fq468-owned-replay-step-has-an-eleven-bit-embedding-position
                   (step (+ (+ 2 (+ 2 clear (* 2 drain-stalls))) (* 2 wait)))
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-replay-position-persists-through-the-qualified-embedding-clocks
                   (n hold-clocks) (k (+ 2 (+ (+ 2 (+ 2 clear (* 2 drain-stalls))) (* 2 wait)))))
                 (:instance fq468-shell-and-ingress-observe-the-same-replay-position
                   (k (+ 2 (+ (+ 2 (+ 2 clear (* 2 drain-stalls))) (* 2 wait))))
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-shell-and-ingress-observe-the-same-replay-position
                   (k (fq468-after-clocks hold-clocks (+ 2 (+ (+ 2 (+ 2 clear (* 2 drain-stalls))) (* 2 wait)))))
                   (outs (fq468-outputs envs initst))))
           :in-theory (union-theories (theory 'minimal-theory)
                       '(fq468-embedding-post-clear-start-window fq468-tape-indexed-replay-clock))
           :do-not '(generalize eliminate-destructors)
           :do-not-induct t))
  :rule-classes nil)
