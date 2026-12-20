(in-package "SV")

(include-book "kv-ddr-response-fifo-destination-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-ddr-response-fifo-source" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-kv-ddr-response-core-edge (k envs)
  (lhs-eval-zx '("core_clk_i") (nth (+ 1 k) envs)))

(defund fq468-kv-ddr-response-destination-pin (name k outs)
  (fq468-projection-tile-pin name (fq468-kv-ddr-response-fifo-destination-ports-fsm-output-map) k outs))

(defund fq468-kv-ddr-response-destination-clock (k envs outs)
  (and (fq468-clock (fq468-kv-ddr-response-fifo-destination-ports-fsm-constraints) k envs outs)
       (unsigned-byte-p 1 (fq468-kv-ddr-response-core-edge k envs))
       (equal (fq468-kv-ddr-response-destination-pin 'reset-low-seen k outs) 1)
       (equal (fq468-kv-ddr-response-destination-pin 'reset-rise-seen (+ 1 k) outs) 1)
       (equal (fq468-kv-ddr-response-destination-pin 'reset-after-seen (+ 2 k) outs) 1)
       (unsigned-byte-p 3 (fq468-kv-ddr-response-destination-pin 'pointer-seen k outs))
       (unsigned-byte-p 3 (fq468-kv-ddr-response-destination-pin 'gray-seen k outs))
       (unsigned-byte-p 3 (fq468-kv-ddr-response-destination-pin 'visible-seen k outs))
       (unsigned-byte-p 1 (fq468-kv-ddr-response-destination-pin 'valid-seen k outs))
       (unsigned-byte-p 1 (fq468-kv-ddr-response-destination-pin 'ready-seen k outs))
       (equal (fq468-kv-ddr-response-destination-pin 'ready-rise-seen (+ 1 k) outs)
              (fq468-kv-ddr-response-destination-pin 'ready-seen k outs))))

(defund fq468-kv-ddr-response-destination-advance (k envs outs)
  (and (equal (fq468-kv-ddr-response-core-edge k envs) 1)
       (fq468-kv-ddr-response-pop
        (fq468-kv-ddr-response-destination-pin 'valid-seen k outs)
        (fq468-kv-ddr-response-destination-pin 'ready-seen k outs))))

(defund fq468-kv-ddr-response-destination-capture (k envs outs)
  (fq468-kv-ddr-response-captures
   (fq468-kv-ddr-response-core-edge k envs)
   (fq468-kv-ddr-response-destination-pin 'pointer-seen k outs)
   (fq468-kv-ddr-response-destination-pin 'gray-seen k outs)
   (fq468-kv-ddr-response-destination-pin 'visible-seen k outs)
   (fq468-kv-ddr-response-destination-pin 'valid-seen k outs)
   (fq468-kv-ddr-response-destination-pin 'ready-seen k outs)))

(defund fq468-kv-ddr-response-destination-slot (k outs)
  (fq468-kv-ddr-response-slot
   (fq468-kv-ddr-response-read-pointer
    (fq468-kv-ddr-response-destination-pin 'pointer-seen k outs)
    (fq468-kv-ddr-response-destination-pin 'valid-seen k outs)
    (fq468-kv-ddr-response-destination-pin 'ready-seen k outs))
   (fq468-kv-ddr-response-destination-pin 'memory-seen k outs)))

(defund fq468-kv-ddr-response-destination-data-clock (k envs outs)
  (let ((memory (fq468-kv-ddr-response-destination-pin 'memory-seen k outs)))
    (and (fq468-kv-ddr-response-destination-clock k envs outs)
         (unsigned-byte-p 260 (fq468-kv-ddr-response-destination-pin 'data-seen k outs))
         (unsigned-byte-p 1040 (4vec->upper memory))
         (unsigned-byte-p 1040 (4vec->lower memory)))))

(defthm fq468-g50-kv-response-destination-clock-updates-the-physical-control
  (let* ((outs (fq468-outputs envs initst))
         (next (+ 2 k))
         (pointer (fq468-kv-ddr-response-destination-pin 'pointer-seen k outs))
         (gray (fq468-kv-ddr-response-destination-pin 'gray-seen k outs))
         (visible (fq468-kv-ddr-response-destination-pin 'visible-seen k outs))
         (valid (fq468-kv-ddr-response-destination-pin 'valid-seen k outs))
         (ready (fq468-kv-ddr-response-destination-pin 'ready-seen k outs))
         (pop (fq468-kv-ddr-response-pop valid ready))
         (fetch (fq468-kv-ddr-response-prefetch pointer gray visible valid ready))
         (advance (fq468-kv-ddr-response-destination-advance k envs outs))
         (capture (fq468-kv-ddr-response-destination-capture k envs outs))
         (new (fq468-kv-ddr-response-read-pointer pointer valid ready)))
    (implies (fq468-kv-ddr-response-destination-clock k envs outs)
             (and (equal (fq468-kv-ddr-response-destination-pin 'pop k outs) (if pop 1 0))
                  (equal (fq468-kv-ddr-response-destination-pin 'prefetch k outs) (if fetch 1 0))
                  (equal (fq468-kv-ddr-response-destination-pin 'pointer-seen next outs) (if advance new pointer))
                  (equal (fq468-kv-ddr-response-destination-pin 'gray-seen next outs)
                         (if advance (fq468-kv-ddr-fifo-gray new) gray))
                  (equal (fq468-kv-ddr-response-destination-pin 'valid-seen next outs)
                         (cond (capture 1) (advance 0) (t valid))))))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-response-fifo-control-follows-the-core-edge-and-lookahead
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory
           (e/d (fq468-kv-ddr-response-destination-clock fq468-kv-ddr-response-destination-pin
                 fq468-kv-ddr-response-destination-advance fq468-kv-ddr-response-destination-capture
                 fq468-kv-ddr-response-captures fq468-kv-ddr-response-core-edge
                 fq468-clock fq468-outputs fq468-projection-tile-pin
                 fq468-kv-ddr-response-fifo-destination-ports-fsm-output-map)
                (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                 nth nthcdr take loghead logtail logxor unsigned-byte-p lhprobe-constraintlist-overridemux-eval
                 svex-envlists-ovtestsimilar (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-kv-response-destination-clock-captures-the-selected-slot-or-keeps-its-data
  (let* ((outs (fq468-outputs envs initst))
         (capture (fq468-kv-ddr-response-destination-capture k envs outs))
         (cell (fq468-kv-ddr-response-destination-slot k outs))
         (data (fq468-kv-ddr-response-destination-pin 'data-seen k outs)))
    (implies (and (fq468-kv-ddr-response-destination-data-clock k envs outs)
                  (or (not capture) (integerp cell)))
             (equal (fq468-kv-ddr-response-destination-pin 'data-seen (+ 2 k) outs)
                    (if capture cell data))))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-response-fifo-captures-the-selected-current-or-next-slot
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))
                   (hi (4vec->upper (fq468-kv-ddr-response-destination-pin 'memory-seen k (fq468-outputs envs initst))))
                   (lo (4vec->lower (fq468-kv-ddr-response-destination-pin 'memory-seen k (fq468-outputs envs initst))))))
           :in-theory
           (e/d (fq468-kv-ddr-response-destination-data-clock fq468-kv-ddr-response-destination-clock
                 fq468-kv-ddr-response-destination-pin fq468-kv-ddr-response-destination-capture
                 fq468-kv-ddr-response-destination-slot fq468-kv-ddr-response-core-edge fq468-clock fq468-outputs
                 fq468-kv-ddr-response-fifo-destination-ports-fsm-output-map fq468-projection-tile-pin)
                (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                 nth nthcdr take loghead 4vec-part-select 4vec 4vec->upper 4vec->lower 4vec-fix-is-4vec-of-fields
                 unsigned-byte-p lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                 (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)
