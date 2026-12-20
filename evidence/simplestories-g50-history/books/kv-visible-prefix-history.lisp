(in-package "SV")

(include-book "kv-visible-prefix-array" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-noncommit-prefix-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-kv-visible-prefix-clock (k envs outs)
  (and (fq468-clock (fq468-successor-kv-commit-ports-fsm-constraints) k envs outs)
       (equal (fq468-successor-kv-pin 'reset-low-seen k outs) 1)
       (equal (fq468-successor-kv-pin 'clear-low-seen k outs) 0)
       (equal (fq468-successor-kv-pin 'terminal-low-seen k outs) 0)
       (equal (fq468-successor-kv-pin 'lock-seen k outs) 1)
       (equal (fq468-successor-kv-pin 'fault-seen k outs) 0)
       (equal (fq468-successor-kv-pin 'upstream-seen k outs) 0)
       (equal (fq468-successor-kv-pin 'endpoint-seen k outs) 0)
       (unsigned-byte-p 72 (fq468-kv-persisted-owner-pin 'prefix-seen k outs))))

(local (defthm fq468-kv-prefix-array-observers-use-the-same-physical-registers
  (equal (fq468-successor-kv-pin 'prefix-memory-seen k outs)
         (fq468-kv-persisted-owner-pin 'prefix-seen k outs))
  :hints (("Goal" :in-theory (enable fq468-successor-kv-pin fq468-kv-persisted-owner-pin fq468-frame-buffer-pin
                                     (:e fq468-successor-kv-commit-ports-fsm-output-map)
                                     (:e fq468-kv-persisted-owner-ports-fsm-output-map))))
  :rule-classes nil))

(defthm fq468-g50-healthy-cache-prefix-bus-reflects-the-physical-prefix-array
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-kv-visible-prefix-clock k envs outs)
             (equal (fq468-successor-kv-pin 'prefixes k outs)
                    (fq468-kv-prefix-array-to-visible-word
                     6 (fq468-kv-persisted-owner-pin 'prefix-seen k outs)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-live-cache-prefix-output-packs-all-six-physical-registers (base-cycle k))
                 (:instance fq468-kv-prefix-array-observers-use-the-same-physical-registers
                   (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-kv-visible-prefix-clock fq468-successor-kv-pin fq468-kv-persisted-owner-pin
                            fq468-frame-buffer-pin fq468-clock fq468-outputs)
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take unsigned-byte-p fq468-kv-prefix-array-to-visible-word
                            (:e fq468-kv-prefix-array-to-visible-word)
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-visible-cache-prefixes-persist-between-qualified-noncommit-samples
  (let* ((outs (fq468-outputs envs initst))
         (after (+ k (* 2 n))))
    (implies (and (natp k) (natp n) (fq468-kv-visible-prefix-clock k envs outs)
                  (fq468-kv-noncommit-prefix-window n k envs outs)
                  (fq468-kv-visible-prefix-clock after envs outs))
             (equal (fq468-successor-kv-pin 'prefixes after outs)
                    (fq468-successor-kv-pin 'prefixes k outs))))
  :hints (("Goal"
           :use (fq468-g50-healthy-cache-prefix-bus-reflects-the-physical-prefix-array
                 (:instance fq468-g50-healthy-cache-prefix-bus-reflects-the-physical-prefix-array (k (+ k (* 2 n))))
                 fq468-g50-noncommit-cache-prefix-array-persists-across-the-qualified-history)
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
