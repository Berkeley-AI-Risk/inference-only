(in-package "SV")

(include-book "terminal-layer-five-commit-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "layer-successor-kv-commit" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-terminal-datapath-commit-pin (name k outs)
  (fq468-frame-buffer-pin (fq468-terminal-datapath-commit-ports-fsm-output-map) name k outs))

(defund fq468-terminal-layer-five-kv-acceptance-clock (position k envs outs)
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
         (unsigned-byte-p 11 position)
         (equal (fq468-successor-kv-pin 'layer-seen k outs) 5)
         (equal (fq468-successor-kv-pin 'pending-layer-seen k outs) 5)
         (equal (fq468-successor-kv-pin 'position-seen k outs) position)
         (equal (fq468-successor-kv-pin 'pending-position-seen k outs) position)
         (unsigned-byte-p 72 prefix-memory)
         (equal (loghead 12 prefix-memory) position))))

(defund fq468-terminal-layer-five-datapath-commit-clock (position k envs outs)
  (and (fq468-clock (fq468-terminal-datapath-commit-ports-fsm-constraints) k envs outs)
       (equal (fq468-terminal-datapath-commit-pin 'reset-low-seen k outs) 1)
       (equal (fq468-terminal-datapath-commit-pin 'reset-rise-seen (+ 1 k) outs) 1)
       (equal (fq468-terminal-datapath-commit-pin 'reset-after-seen (+ 2 k) outs) 1)
       (equal (fq468-terminal-datapath-commit-pin 'clear-seen k outs) 0)
       (equal (fq468-terminal-datapath-commit-pin 'clear-rise-seen (+ 1 k) outs) 0)
       (equal (fq468-terminal-datapath-commit-pin 'locked-seen k outs) 1)
       (equal (fq468-terminal-datapath-commit-pin 'fault-seen k outs) 0)
       (equal (fq468-terminal-datapath-commit-pin 'upstream-seen k outs) 0)
       (equal (fq468-terminal-datapath-commit-pin 'child-seen k outs) 0)
       (equal (fq468-terminal-datapath-commit-pin 'engine-seen k outs) 7)
       (equal (fq468-terminal-datapath-commit-pin 'stage-seen k outs) 16)
       (equal (fq468-terminal-datapath-commit-pin 'layer-seen k outs) 5)
       (equal (fq468-terminal-datapath-commit-pin 'position-seen k outs) position)
       (equal (fq468-terminal-datapath-commit-pin 'owned-seen k outs) 1)
       (unsigned-byte-p 5 (fq468-terminal-datapath-commit-pin 'expected-stage-seen k outs))
       (unsigned-byte-p 3 (fq468-terminal-datapath-commit-pin 'expected-layer-seen k outs))))

(local (defthm fq468-terminal-datapath-and-cache-share-the-actual-layer-five-commit
  (and (equal (fq468-terminal-datapath-commit-pin 'valid k outs)
              (fq468-successor-kv-pin 'valid-seen k outs))
       (equal (fq468-terminal-datapath-commit-pin 'ready-seen k outs)
              (fq468-successor-kv-pin 'ready k outs)))
  :hints (("Goal"
           :in-theory (enable fq468-terminal-datapath-commit-pin fq468-successor-kv-pin fq468-frame-buffer-pin
                              (:e fq468-terminal-datapath-commit-ports-fsm-output-map)
                              (:e fq468-successor-kv-commit-ports-fsm-output-map))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-terminal-commit-publishes-the-layer-five-prefix-and-clears-the-owner
  (let* ((outs (fq468-outputs envs initst))
         (after (+ 2 k))
         (prefixes (fq468-successor-kv-pin 'prefixes k outs)))
    (implies (and (fq468-terminal-layer-five-kv-acceptance-clock position k envs outs)
                  (fq468-terminal-layer-five-datapath-commit-clock position k envs outs))
             (and (equal (fq468-successor-kv-pin 'valid-seen k outs) 1)
                  (equal (fq468-successor-kv-pin 'ready k outs) 1)
                  (equal (fq468-successor-kv-pin 'legal k outs) 1)
                  (equal (loghead 12 (logtail 60 prefixes)) position)
                  (equal (fq468-successor-kv-pin 'prefixes after outs)
                         (logapp 60 prefixes (logapp 12 (+ 1 position) (logtail 72 prefixes))))
                  (equal (fq468-successor-kv-pin 'persisted-seen after outs) 0)
                  (equal (fq468-terminal-datapath-commit-pin 'done-seen after outs) 1)
                  (equal (fq468-terminal-datapath-commit-pin 'owned-seen after outs) 0)
                  (equal (fq468-terminal-datapath-commit-pin 'expected-layer-seen after outs) 0)
                  (equal (fq468-terminal-datapath-commit-pin 'expected-stage-seen after outs) 0))))
  :hints (("Goal"
           :use ((:instance fq468-g50-successor-cache-commit-updates-only-the-owned-physical-prefix
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-g50-layer-five-physical-commit-retires-the-owned-transaction
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-g50-successor-datapath-offers-commit-before-ready (base-cycle k))
                 (:instance fq468-terminal-datapath-and-cache-share-the-actual-layer-five-commit
                   (outs (fq468-outputs envs initst))))
           :in-theory
           (e/d (fq468-terminal-layer-five-kv-acceptance-clock fq468-terminal-layer-five-datapath-commit-clock
                 fq468-terminal-datapath-commit-pin fq468-successor-kv-pin fq468-frame-buffer-pin
                 fq468-clock fq468-outputs unsigned-byte-p acl2::integer-range-p)
                ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                 nth nthcdr take loghead logtail logapp lhprobe-constraintlist-overridemux-eval
                 svex-envlists-ovtestsimilar (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)
