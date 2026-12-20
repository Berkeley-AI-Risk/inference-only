(in-package "SV")

(include-book "kv-ddr-request-fifo-destination-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-ddr-request-fifo-destination-control-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-ddr-request-fifo-source" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-kv-ddr-request-app-edge (k envs)
  (lhs-eval-zx '("app_clk_i") (nth (+ 1 k) envs)))

(defund fq468-kv-ddr-request-destination-pin (name k outs)
  (fq468-projection-tile-pin name (fq468-kv-ddr-request-fifo-destination-control-ports-fsm-output-map) k outs))

(defund fq468-kv-ddr-request-prefetch-pin (name k outs)
  (fq468-projection-tile-pin name (fq468-kv-ddr-request-fifo-destination-ports-fsm-output-map) k outs))

(defund fq468-kv-ddr-request-destination-clock (k envs outs)
  (and (fq468-clock (fq468-kv-ddr-request-fifo-destination-control-ports-fsm-constraints) k envs outs)
       (unsigned-byte-p 1 (fq468-kv-ddr-request-app-edge k envs))
       (equal (fq468-kv-ddr-request-destination-pin 'reset-low-seen k outs) 1)
       (equal (fq468-kv-ddr-request-destination-pin 'reset-rise-seen (+ 1 k) outs) 1)
       (equal (fq468-kv-ddr-request-destination-pin 'reset-after-seen (+ 2 k) outs) 1)
       (unsigned-byte-p 3 (fq468-kv-ddr-request-destination-pin 'pointer-seen k outs))
       (unsigned-byte-p 3 (fq468-kv-ddr-request-destination-pin 'gray-seen k outs))
       (unsigned-byte-p 3 (fq468-kv-ddr-request-destination-pin 'visible-seen k outs))
       (unsigned-byte-p 1 (fq468-kv-ddr-request-destination-pin 'valid-seen k outs))
       (unsigned-byte-p 1 (fq468-kv-ddr-request-destination-pin 'ready-seen k outs))
       (equal (fq468-kv-ddr-request-destination-pin 'ready-rise-seen (+ 1 k) outs)
              (fq468-kv-ddr-request-destination-pin 'ready-seen k outs))))

(defthm fq468-g50-kv-request-destination-clock-updates-the-physical-control
  (let* ((outs (fq468-outputs envs initst))
         (next (+ 2 k))
         (app-edge (fq468-kv-ddr-request-app-edge k envs))
         (pointer (fq468-kv-ddr-request-destination-pin 'pointer-seen k outs))
         (gray (fq468-kv-ddr-request-destination-pin 'gray-seen k outs))
         (visible (fq468-kv-ddr-request-destination-pin 'visible-seen k outs))
         (valid (fq468-kv-ddr-request-destination-pin 'valid-seen k outs))
         (ready (fq468-kv-ddr-request-destination-pin 'ready-seen k outs))
         (fetch (and (equal valid 0) (not (equal gray visible))))
         (take (and (equal valid 1) (equal ready 1)))
         (advance (and (equal app-edge 1) take))
         (capture (and (equal app-edge 1) fetch))
         (new (loghead 3 (+ 1 pointer))))
    (implies (fq468-kv-ddr-request-destination-clock k envs outs)
             (and (equal (fq468-kv-ddr-request-destination-pin 'prefetch k outs) (if fetch 1 0))
                  (equal (fq468-kv-ddr-request-destination-pin 'pop k outs) (if take 1 0))
                  (equal (fq468-kv-ddr-request-destination-pin 'pointer-seen next outs) (if advance new pointer))
                  (equal (fq468-kv-ddr-request-destination-pin 'gray-seen next outs)
                         (if advance (fq468-kv-ddr-fifo-gray new) gray))
                  (equal (fq468-kv-ddr-request-destination-pin 'valid-seen next outs)
                         (cond (advance 0) (capture 1) (t valid))))))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-request-fifo-destination-advances-only-on-the-app-transfer
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory
           (e/d (fq468-kv-ddr-request-destination-clock fq468-kv-ddr-request-destination-pin
                 fq468-kv-ddr-request-app-edge fq468-kv-ddr-fifo-gray fq468-clock fq468-outputs
                 fq468-kv-ddr-request-fifo-destination-control-ports-fsm-output-map fq468-projection-tile-pin)
                (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                 nth nthcdr take unsigned-byte-p loghead logtail logxor
                 lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                 (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-kv-request-destination-clock-retains-an-existing-offer
  (let* ((outs (fq468-outputs envs initst))
         (data (fq468-kv-ddr-request-destination-pin 'data-seen k outs))
         (next (+ 2 k)))
    (implies (and (fq468-kv-ddr-request-destination-clock k envs outs)
                  (fq468-clock (fq468-kv-ddr-request-fifo-destination-ports-fsm-constraints) k envs outs)
                  (equal (fq468-kv-ddr-request-destination-pin 'valid-seen k outs) 1)
                  (unsigned-byte-p 318 data))
             (equal (fq468-kv-ddr-request-destination-pin 'data-seen next outs) data)))
  :hints (("Goal"
           :cases ((equal (fq468-kv-ddr-request-app-edge k envs) 0))
           :use ((:instance fq468-g50-kv-request-fifo-holds-its-offer-until-the-app-pops-it
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-g50-kv-request-fifo-keeps-data-without-an-app-edge
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory
           (e/d (fq468-kv-ddr-request-destination-clock fq468-kv-ddr-request-destination-pin
                 fq468-kv-ddr-request-app-edge fq468-clock fq468-outputs fq468-projection-tile-pin
                 fq468-kv-ddr-request-fifo-destination-control-ports-fsm-output-map)
                (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                 nth nthcdr take unsigned-byte-p lhprobe-constraintlist-overridemux-eval
                 svex-envlists-ovtestsimilar (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-kv-ddr-request-prefetch-clock (k envs outs)
  (let ((memory (fq468-kv-ddr-request-prefetch-pin 'memory-seen k outs)))
    (and (fq468-clock (fq468-kv-ddr-request-fifo-destination-ports-fsm-constraints) k envs outs)
         (equal (fq468-kv-ddr-request-prefetch-pin 'reset-low-seen k outs) 1)
         (equal (fq468-kv-ddr-request-prefetch-pin 'reset-rise-seen (+ 1 k) outs) 1)
         (equal (fq468-kv-ddr-request-prefetch-pin 'reset-after-seen (+ 2 k) outs) 1)
         (unsigned-byte-p 3 (fq468-kv-ddr-request-destination-pin 'pointer-seen k outs))
         (unsigned-byte-p 3 (fq468-kv-ddr-request-destination-pin 'gray-seen k outs))
         (unsigned-byte-p 3 (fq468-kv-ddr-request-destination-pin 'visible-seen k outs))
         (not (equal (fq468-kv-ddr-request-destination-pin 'gray-seen k outs)
                     (fq468-kv-ddr-request-destination-pin 'visible-seen k outs)))
         (equal (fq468-kv-ddr-request-destination-pin 'valid-seen k outs) 0)
         (unsigned-byte-p 1272 (4vec->upper memory))
         (unsigned-byte-p 1272 (4vec->lower memory)))))

(defthm fq468-g50-kv-request-destination-prefetch-registers-the-addressed-physical-packet
  (let* ((outs (fq468-outputs envs initst))
         (memory (fq468-kv-ddr-request-prefetch-pin 'memory-seen k outs))
         (pointer (fq468-kv-ddr-request-destination-pin 'pointer-seen k outs)))
    (implies (and (fq468-kv-ddr-request-prefetch-clock k envs outs)
                  (integerp (fq468-kv-ddr-request-slot pointer memory)))
             (and (equal (fq468-kv-ddr-request-destination-pin 'valid-seen (+ 2 k) outs) 1)
                  (equal (fq468-kv-ddr-request-destination-pin 'data-seen (+ 2 k) outs)
                         (fq468-kv-ddr-request-slot pointer memory)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-request-fifo-prefetch-captures-the-visible-owned-slot
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))
                   (hi (4vec->upper (fq468-kv-ddr-request-prefetch-pin 'memory-seen k (fq468-outputs envs initst))))
                   (lo (4vec->lower (fq468-kv-ddr-request-prefetch-pin 'memory-seen k (fq468-outputs envs initst))))))
           :in-theory
           (e/d (fq468-kv-ddr-request-prefetch-clock fq468-kv-ddr-request-fifo-destination-ports-fsm-output-map
                 fq468-kv-ddr-request-fifo-destination-control-ports-fsm-output-map
                 fq468-kv-ddr-request-prefetch-pin fq468-kv-ddr-request-destination-pin
                 fq468-kv-ddr-request-slot fq468-clock fq468-outputs fq468-projection-tile-pin)
                (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                 nth nthcdr take loghead 4vec-part-select 4vec 4vec->upper 4vec->lower 4vec-fix-is-4vec-of-fields
                 unsigned-byte-p lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                 (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)
