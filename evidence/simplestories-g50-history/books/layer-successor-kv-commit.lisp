(in-package "SV")

(include-book "layer-successor-kv-commit-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "layer-successor-datapath-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-frame-buffer-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-successor-kv-pin (key k outs)
  (fq468-frame-buffer-pin (fq468-successor-kv-commit-ports-fsm-output-map) key k outs))

(defund fq468-successor-datapath-pin (key k outs)
  (fq468-frame-buffer-pin (fq468-successor-datapath-ports-fsm-output-map) key k outs))

(defund fq468-successor-kv-acceptance-clock (layer position k envs outs)
  (let ((prefix-memory (fq468-successor-kv-pin 'prefix-memory-seen k outs)))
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
         (equal (fq468-successor-kv-pin 'persisted-seen k outs) 1)
         (equal (fq468-successor-kv-pin 'attention-seen k outs) 0)
         (equal (fq468-successor-kv-pin 'consumed-seen k outs) 0)
         (natp layer) (< layer 5) (natp position) (< position 2048)
         (equal (fq468-successor-kv-pin 'layer-seen k outs) layer)
         (equal (fq468-successor-kv-pin 'pending-layer-seen k outs) layer)
         (equal (fq468-successor-kv-pin 'position-seen k outs) position)
         (equal (fq468-successor-kv-pin 'pending-position-seen k outs) position)
         (unsigned-byte-p 72 prefix-memory)
         (equal (loghead 12 (logtail (* 12 (- 5 layer)) prefix-memory)) position))))

(defund fq468-successor-datapath-commit-clock (layer position k envs outs)
  (and (fq468-clock (fq468-successor-datapath-ports-fsm-constraints) k envs outs)
       (equal (fq468-successor-datapath-pin 'reset-low-seen k outs) 1)
       (equal (fq468-successor-datapath-pin 'reset-rise-seen (+ 1 k) outs) 1)
       (equal (fq468-successor-datapath-pin 'reset-after-seen (+ 2 k) outs) 1)
       (equal (fq468-successor-datapath-pin 'clear-seen k outs) 0)
       (equal (fq468-successor-datapath-pin 'clear-rise-seen (+ 1 k) outs) 0)
       (equal (fq468-successor-datapath-pin 'fault-seen k outs) 0)
       (equal (fq468-successor-datapath-pin 'lock-seen k outs) 1)
       (equal (fq468-successor-datapath-pin 'upstream-seen k outs) 0)
       (equal (fq468-successor-datapath-pin 'child-seen k outs) 0)
       (equal (fq468-successor-datapath-pin 'engine-seen k outs) 7)
       (equal (fq468-successor-datapath-pin 'current-stage-seen k outs) 16)
       (equal (fq468-successor-datapath-pin 'current-layer-seen k outs) layer)
       (equal (fq468-successor-datapath-pin 'current-position-seen k outs) position)
       (equal (fq468-successor-datapath-pin 'owned-seen k outs) 1)
       (equal (fq468-successor-datapath-pin 'position-seen k outs) position)
       (unsigned-byte-p 5 (fq468-successor-datapath-pin 'expected-stage-seen k outs))
       (unsigned-byte-p 3 (fq468-successor-datapath-pin 'expected-layer-seen k outs))))

(local (defthm fq468-successor-kv-and-datapath-see-one-commit-handshake
  (and (equal (fq468-successor-kv-pin 'valid-seen k outs) (fq468-successor-datapath-pin 'commit-valid k outs))
       (equal (fq468-successor-kv-pin 'ready k outs) (fq468-successor-datapath-pin 'commit-ready-seen k outs))
       (equal (fq468-successor-kv-pin 'next-prefixes k outs) (fq468-successor-kv-pin 'prefixes k outs))
       (equal (fq468-successor-kv-pin 'next-persisted k outs) (fq468-successor-kv-pin 'persisted-seen k outs))
       (equal (fq468-successor-datapath-pin 'next-done k outs) (fq468-successor-datapath-pin 'done-seen k outs))
       (equal (fq468-successor-datapath-pin 'next-expected-stage k outs)
              (fq468-successor-datapath-pin 'expected-stage-seen k outs))
       (equal (fq468-successor-datapath-pin 'next-expected-layer k outs)
              (fq468-successor-datapath-pin 'expected-layer-seen k outs)))
  :hints (("Goal"
           :in-theory (e/d (fq468-successor-kv-pin fq468-successor-datapath-pin fq468-frame-buffer-pin
                            fq468-successor-kv-commit-ports-fsm-output-map fq468-successor-datapath-ports-fsm-output-map)
                           (lhs-eval-zx lhs-eval-zx-of-cons nth))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-successor-commit-publishes-the-physical-prefix-and-retires-the-stage
  (let* ((outs (fq468-outputs envs initst)) (next (+ 2 k)) (shift (* 12 layer))
         (prefixes (fq468-successor-kv-pin 'prefixes k outs)))
    (implies (and (fq468-successor-kv-acceptance-clock layer position k envs outs)
                  (fq468-successor-datapath-commit-clock layer position k envs outs))
             (and (equal (fq468-successor-kv-pin 'valid-seen k outs) 1)
                  (equal (fq468-successor-kv-pin 'ready k outs) 1)
                  (equal (fq468-successor-kv-pin 'legal k outs) 1)
                  (equal (loghead 12 (logtail shift prefixes)) position)
                  (equal (fq468-successor-kv-pin 'prefixes next outs)
                         (logapp shift prefixes (logapp 12 (+ 1 position) (logtail (+ 12 shift) prefixes))))
                  (equal (fq468-successor-kv-pin 'persisted-seen next outs) 0)
                  (equal (fq468-successor-datapath-pin 'done-seen next outs) 1)
                  (equal (fq468-successor-datapath-pin 'expected-layer-seen next outs) (+ 1 layer))
                  (equal (fq468-successor-datapath-pin 'expected-stage-seen next outs) 0))))
  :hints (("Goal"
           :use ((:instance fq468-g50-successor-cache-commit-updates-only-the-owned-physical-prefix
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-g50-successor-datapath-offers-commit-before-ready (base-cycle k))
                 (:instance fq468-g50-successor-datapath-commit-retirement-opens-the-next-layer
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-successor-kv-and-datapath-see-one-commit-handshake
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-successor-kv-and-datapath-see-one-commit-handshake
                   (k (+ 2 k)) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-successor-kv-acceptance-clock fq468-successor-datapath-commit-clock
                            fq468-successor-kv-pin fq468-successor-datapath-pin fq468-frame-buffer-pin fq468-clock
                            fq468-successor-kv-commit-ports-fsm-output-map fq468-successor-datapath-ports-fsm-output-map
                            fq468-outputs unsigned-byte-p acl2::integer-range-p)
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence) loghead logtail logapp))
           :do-not-induct t))
  :rule-classes nil)
