(in-package "SV")

(include-book "kv-persisted-owner-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "layer-successor-kv-commit" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-kv-persisted-owner-pin (key k outs)
  (fq468-frame-buffer-pin (fq468-kv-persisted-owner-ports-fsm-output-map) key k outs))

(defund fq468-kv-persisted-owner (k outs)
  (list (fq468-kv-persisted-owner-pin 'persisted-seen k outs)
        (fq468-kv-persisted-owner-pin 'layer-seen k outs)
        (fq468-kv-persisted-owner-pin 'position-seen k outs)
        (fq468-kv-persisted-owner-pin 'prefix-seen k outs)))

(defund fq468-kv-persisted-owner-clock (k envs outs)
  (and (fq468-clock (fq468-kv-persisted-owner-ports-fsm-constraints) k envs outs)
       (equal (fq468-kv-persisted-owner-pin 'reset-low-seen k outs) 1)
       (equal (fq468-kv-persisted-owner-pin 'reset-rise-seen (+ 1 k) outs) 1)
       (equal (fq468-kv-persisted-owner-pin 'reset-after-seen (+ 2 k) outs) 1)
       (equal (fq468-kv-persisted-owner-pin 'clear-low-seen k outs) 0)
       (equal (fq468-kv-persisted-owner-pin 'clear-rise-seen (+ 1 k) outs) 0)
       (equal (fq468-kv-persisted-owner-pin 'terminal-low-seen k outs) 0)
       (equal (fq468-kv-persisted-owner-pin 'terminal-rise-seen (+ 1 k) outs) 0)
       (equal (fq468-kv-persisted-owner-pin 'valid-low-seen k outs) 0)
       (equal (fq468-kv-persisted-owner-pin 'valid-rise-seen (+ 1 k) outs) 0)
       (member-equal (fq468-kv-persisted-owner-pin 'phase-seen k outs) '(4 5 6 7))
       (unsigned-byte-p 3 (fq468-kv-persisted-owner-pin 'layer-seen k outs))
       (unsigned-byte-p 12 (fq468-kv-persisted-owner-pin 'position-seen k outs))
       (unsigned-byte-p 72 (fq468-kv-persisted-owner-pin 'prefix-seen k outs))))

(local (defthm fq468-g50-persisted-cache-owner-holds-for-one-qualified-clock
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-kv-persisted-owner-clock k envs outs)
                  (equal (fq468-kv-persisted-owner-pin 'persisted-seen k outs) 1))
             (equal (fq468-kv-persisted-owner (+ 2 k) outs)
                    (fq468-kv-persisted-owner k outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-pending-cache-owner-and-prefixes-survive-attention-clocks
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-kv-persisted-owner-clock fq468-kv-persisted-owner fq468-kv-persisted-owner-pin
                            fq468-frame-buffer-pin fq468-outputs fq468-clock)
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take unsigned-byte-p lhprobe-constraintlist-overridemux-eval
                            svex-envlists-ovtestsimilar (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil))

(defun fq468-kv-persisted-owner-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-kv-persisted-owner-clock k envs outs)
         (fq468-kv-persisted-owner-window (1- n) (+ 2 k) envs outs))))

(local (defthm fq468-kv-persisted-owner-first-field
  (equal (car (fq468-kv-persisted-owner k outs))
         (fq468-kv-persisted-owner-pin 'persisted-seen k outs))
  :hints (("Goal" :in-theory (enable fq468-kv-persisted-owner)))))

(defthm fq468-g50-persisted-cache-owner-survives-an-attention-window
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp n) (natp k)
                  (equal (fq468-kv-persisted-owner-pin 'persisted-seen k outs) 1)
                  (fq468-kv-persisted-owner-window n k envs outs))
             (equal (fq468-kv-persisted-owner (+ k (* 2 n)) outs)
                    (fq468-kv-persisted-owner k outs))))
  :hints (("Goal"
           :induct (fq468-kv-persisted-owner-window n k envs (fq468-outputs envs initst))
           :in-theory (disable fq468-outputs fq468-kv-persisted-owner-clock
                               fq468-kv-persisted-owner fq468-kv-persisted-owner-pin)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (fq468-g50-persisted-cache-owner-holds-for-one-qualified-clock
                 (:instance fq468-kv-persisted-owner-first-field
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-kv-persisted-owner-first-field
                   (k (+ 2 k)) (outs (fq468-outputs envs initst))))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-kv-persisted-owner-commit-clock (layer position k envs outs)
  (and (fq468-clock (fq468-successor-kv-commit-ports-fsm-constraints) k envs outs)
       (equal (fq468-successor-kv-pin 'reset-low-seen k outs) 1)
       (equal (fq468-successor-kv-pin 'reset-rise-seen (+ 1 k) outs) 1)
       (equal (fq468-successor-kv-pin 'reset-after-seen (+ 2 k) outs) 1)
       (equal (fq468-successor-kv-pin 'clear-low-seen k outs) 0)
       (equal (fq468-successor-kv-pin 'clear-rise-seen (+ 1 k) outs) 0)
       (equal (fq468-successor-kv-pin 'terminal-low-seen k outs) 0)
       (equal (fq468-successor-kv-pin 'terminal-rise-seen (+ 1 k) outs) 0)
       (equal (fq468-successor-kv-pin 'lock-seen k outs) 1)
       (equal (fq468-successor-kv-pin 'fault-seen k outs) 0)
       (equal (fq468-successor-kv-pin 'upstream-seen k outs) 0)
       (equal (fq468-successor-kv-pin 'endpoint-seen k outs) 0)
       (equal (fq468-successor-kv-pin 'phase-seen k outs) 4)
       (equal (fq468-successor-kv-pin 'valid-seen k outs) 1)
       (equal (fq468-successor-kv-pin 'attention-seen k outs) 0)
       (equal (fq468-successor-kv-pin 'consumed-seen k outs) 0)
       (natp layer) (< layer 6) (natp position) (< position 2048)
       (equal (fq468-successor-kv-pin 'layer-seen k outs) layer)
       (equal (fq468-successor-kv-pin 'position-seen k outs) position)))

(local (defthm fq468-kv-persisted-owner-and-commit-refer-to-the-same-registers
  (and (equal (fq468-kv-persisted-owner k outs)
              (list (fq468-successor-kv-pin 'persisted-seen k outs)
                    (fq468-successor-kv-pin 'pending-layer-seen k outs)
                    (fq468-successor-kv-pin 'pending-position-seen k outs)
                    (fq468-successor-kv-pin 'prefix-memory-seen k outs)))
       (equal (fq468-successor-kv-pin 'next-prefixes k outs) (fq468-successor-kv-pin 'prefixes k outs))
       (equal (fq468-successor-kv-pin 'next-phase k outs) (fq468-successor-kv-pin 'phase-seen k outs))
       (equal (fq468-successor-kv-pin 'next-persisted k outs) (fq468-successor-kv-pin 'persisted-seen k outs)))
  :hints (("Goal"
           :in-theory (e/d (fq468-kv-persisted-owner fq468-kv-persisted-owner-pin fq468-successor-kv-pin
                            fq468-frame-buffer-pin fq468-kv-persisted-owner-ports-fsm-output-map
                            fq468-successor-kv-commit-ports-fsm-output-map)
                           (lhs-eval-zx lhs-eval-zx-of-cons nth))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-cache-commit-publishes-its-persisted-row-on-any-of-the-six-layers
  (let* ((outs (fq468-outputs envs initst))
         (k (+ pending (* 2 n)))
         (next (+ 2 k))
         (shift (* 12 layer))
         (prefixes (fq468-successor-kv-pin 'prefixes k outs)))
    (implies (and (natp n) (natp pending) (unsigned-byte-p 72 prefix-memory)
                  (equal (loghead 12 (logtail (* 12 (- 5 layer)) prefix-memory)) position)
                  (equal (fq468-kv-persisted-owner pending outs) (list 1 layer position prefix-memory))
                  (fq468-kv-persisted-owner-window n pending envs outs)
                  (fq468-kv-persisted-owner-commit-clock layer position k envs outs))
             (and (equal (fq468-successor-kv-pin 'ready k outs) 1)
                  (equal (fq468-successor-kv-pin 'legal k outs) 1)
                  (equal (loghead 12 (logtail shift prefixes)) position)
                  (equal (fq468-successor-kv-pin 'prefixes next outs)
                         (logapp shift prefixes (logapp 12 (+ 1 position) (logtail (+ 12 shift) prefixes))))
                  (equal (fq468-successor-kv-pin 'phase-seen next outs) 0)
                  (equal (fq468-successor-kv-pin 'persisted-seen next outs) 0))))
  :hints (("Goal"
           :use ((:instance fq468-g50-persisted-cache-owner-survives-an-attention-window (k pending))
                 (:instance fq468-kv-persisted-owner-first-field (k pending) (outs (fq468-outputs envs initst)))
                 (:instance fq468-kv-persisted-owner-and-commit-refer-to-the-same-registers
                   (k (+ pending (* 2 n))) (outs (fq468-outputs envs initst)))
                 (:instance fq468-kv-persisted-owner-and-commit-refer-to-the-same-registers
                   (k (+ 2 pending (* 2 n))) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-successor-cache-commit-updates-only-the-owned-physical-prefix
                   (base-cycle (+ pending (* 2 n)))
                   (base-cycle+1 (+ 1 pending (* 2 n)))
                   (base-cycle+2 (+ 2 pending (* 2 n)))))
           :in-theory (e/d (fq468-kv-persisted-owner-commit-clock fq468-successor-kv-pin
                            fq468-frame-buffer-pin fq468-clock fq468-outputs
                            unsigned-byte-p acl2::integer-range-p)
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take fq468-kv-persisted-owner-window
                            fq468-kv-persisted-owner fq468-kv-persisted-owner-pin
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence) loghead logtail logapp))
           :do-not-induct t))
  :rule-classes nil)
