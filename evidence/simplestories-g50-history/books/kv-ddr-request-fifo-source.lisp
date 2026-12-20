(in-package "SV")

(include-book "kv-ddr-request-fifo-source-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "q-operand-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-tile-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-kv-ddr-request-core-edge (k envs)
  (lhs-eval-zx '("core_clk_i") (nth (+ 1 k) envs)))

(defund fq468-kv-ddr-request-source-pin (name k outs)
  (fq468-projection-tile-pin name (fq468-kv-ddr-request-fifo-source-ports-fsm-output-map) k outs))

(defund fq468-kv-ddr-request-source-cell (watch k outs)
  (fq468-kv-ddr-request-slot watch (fq468-kv-ddr-request-source-pin 'memory-seen k outs)))

(defund fq468-kv-ddr-request-source-hit (watch k envs outs)
  (fq468-kv-ddr-request-push-to-slot
   (fq468-kv-ddr-request-core-edge k envs)
   (fq468-kv-ddr-request-source-pin 'valid-seen k outs)
   (fq468-kv-ddr-request-source-pin 'ready-seen k outs)
   (fq468-kv-ddr-request-source-pin 'pointer-seen k outs)
   watch))

(defund fq468-kv-ddr-request-source-clock (k envs outs)
  (let ((memory (fq468-kv-ddr-request-source-pin 'memory-seen k outs))
        (valid (fq468-kv-ddr-request-source-pin 'valid-seen k outs))
        (ready (fq468-kv-ddr-request-source-pin 'ready-seen k outs))
        (packet (fq468-kv-ddr-request-source-pin 'packet-seen k outs))
        (middle (+ 1 k)))
    (and (fq468-clock (fq468-kv-ddr-request-fifo-source-ports-fsm-constraints) k envs outs)
         (unsigned-byte-p 1 (fq468-kv-ddr-request-core-edge k envs))
         (equal (fq468-kv-ddr-request-source-pin 'reset-low-seen k outs) 1)
         (equal (fq468-kv-ddr-request-source-pin 'reset-rise-seen middle outs) 1)
         (equal (fq468-kv-ddr-request-source-pin 'reset-after-seen (+ 2 k) outs) 1)
         (unsigned-byte-p 3 (fq468-kv-ddr-request-source-pin 'pointer-seen k outs))
         (unsigned-byte-p 3 (fq468-kv-ddr-request-source-pin 'gray-seen k outs))
         (unsigned-byte-p 1 valid)
         (unsigned-byte-p 1 ready)
         (unsigned-byte-p 318 packet)
         (equal (fq468-kv-ddr-request-source-pin 'valid-rise-seen middle outs) valid)
         (equal (fq468-kv-ddr-request-source-pin 'ready-rise-seen middle outs) ready)
         (equal (fq468-kv-ddr-request-source-pin 'packet-rise-seen middle outs) packet)
         (unsigned-byte-p 1272 (4vec->upper memory))
         (unsigned-byte-p 1272 (4vec->lower memory)))))

(defthm fq468-kv-ddr-fifo-rails-reconstruct-the-memory-probe
  (equal (4vec (4vec->upper (lhs-eval-zx lhs env)) (4vec->lower (lhs-eval-zx lhs env)))
         (lhs-eval-zx lhs env))
  :hints (("Goal" :use ((:instance 4vec-fix-is-4vec-of-fields (x (lhs-eval-zx lhs env))))
           :in-theory (disable 4vec-fix-is-4vec-of-fields))))

(defthm fq468-g50-kv-request-source-clock-installs-or-holds-the-watched-packet
  (let* ((outs (fq468-outputs envs initst))
         (next (+ 2 k))
         (pointer (fq468-kv-ddr-request-source-pin 'pointer-seen k outs))
         (gray (fq468-kv-ddr-request-source-pin 'gray-seen k outs))
         (fire (and (equal (fq468-kv-ddr-request-source-pin 'valid-seen k outs) 1)
                    (equal (fq468-kv-ddr-request-source-pin 'ready-seen k outs) 1)))
         (advance (and (equal (fq468-kv-ddr-request-core-edge k envs) 1) fire))
         (new (loghead 3 (+ 1 pointer)))
         (old-cell (fq468-kv-ddr-request-source-cell watch k outs))
         (hit (fq468-kv-ddr-request-source-hit watch k envs outs)))
    (implies (and (fq468-kv-ddr-request-source-clock k envs outs)
                  (unsigned-byte-p 2 watch)
                  (or hit (integerp old-cell)))
             (and (equal (fq468-kv-ddr-request-source-pin 'request-take k outs) (if fire 1 0))
                  (equal (fq468-kv-ddr-request-source-pin 'push k outs) (if fire 1 0))
                  (equal (fq468-kv-ddr-request-source-pin 'pointer-seen next outs) (if advance new pointer))
                  (equal (fq468-kv-ddr-request-source-pin 'gray-seen next outs)
                         (if advance (fq468-kv-ddr-fifo-gray new) gray))
                  (equal (fq468-kv-ddr-request-source-cell watch next outs)
                         (if hit (fq468-kv-ddr-request-source-pin 'packet-seen k outs) old-cell)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-request-fifo-source-step-preserves-or-installs-the-watched-slot
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))
                   (hi (4vec->upper (fq468-kv-ddr-request-source-pin 'memory-seen k (fq468-outputs envs initst))))
                   (lo (4vec->lower (fq468-kv-ddr-request-source-pin 'memory-seen k (fq468-outputs envs initst))))))
           :in-theory
           (e/d (acl2::loghead-identity
                 fq468-kv-ddr-request-source-clock fq468-kv-ddr-request-source-pin
                 fq468-kv-ddr-request-source-hit fq468-kv-ddr-request-source-cell
                 fq468-kv-ddr-request-core-edge fq468-kv-ddr-request-slot fq468-clock fq468-outputs
                 fq468-kv-ddr-request-fifo-source-ports-fsm-output-map fq468-projection-tile-pin)
                (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                 nth nthcdr take loghead 4vec-part-select 4vec 4vec->upper 4vec->lower 4vec-fix-is-4vec-of-fields
                 unsigned-byte-p lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                 (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)
