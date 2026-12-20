(in-package "SV")

(include-book "projection-scratch-write-route" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-rotary-scratch-write-context (stage slot k envs outs)
  (and (fq468-clock (fq468-qkv-scratch-ports-fsm-constraints) k envs outs)
       (equal (fq468-projection-scratch-port-pin 'phase-seen k outs) 3)
       (equal (fq468-projection-scratch-port-pin 'stage-seen k outs) stage)
       (equal (fq468-projection-scratch-port-pin 'fault-seen k outs) 0)
       (equal (fq468-projection-scratch-port-pin 'clear-seen k outs) 0)
       (equal (fq468-projection-scratch-port-pin 'lock-seen k outs) 1)
       (equal (fq468-projection-scratch-port-pin 'cf-seen k outs) 0)
       (equal (fq468-projection-scratch-port-pin 'uf-seen k outs) 0)
       (equal (fq468-projection-scratch-port-pin 'cursor-seen k outs) slot)))

(local (defthm fq468-rotary-scratch-route-shares-the-write-observer
  (and (equal (fq468-projection-scratch-port-pin 'valid-seen k outs)
              (fq468-projection-write-pin 'result-valid k outs))
       (equal (fq468-projection-scratch-port-pin 'ready-seen k outs)
              (fq468-projection-write-pin 'ready-seen k outs))
       (equal (fq468-projection-scratch-port-pin 'row-seen k outs)
              (fq468-projection-write-pin 'result-row-seen k outs))
       (equal (fq468-projection-scratch-port-pin 'word-seen k outs)
              (fq468-projection-write-pin 'result-mantissa-seen k outs))
       (equal (fq468-projection-scratch-port-pin 'last-seen k outs)
              (fq468-projection-write-pin 'result-last-seen k outs)))
  :hints (("Goal"
           :in-theory (e/d (fq468-projection-scratch-port-pin fq468-projection-write-pin fq468-frame-buffer-pin
                            fq468-qkv-scratch-ports-fsm-output-map
                            fq468-projection-normalizer-write-clock-fsm-output-map)
                           (lhs-eval-zx lhs-eval-zx-of-cons nth))))))

(local (defthm fq468-rotary-scratch-low-sample-has-no-overrides
  (implies (and (natp k) (svex-envlists-ovtestsimilar (take 3 (nthcdr k envs)) '(nil nil nil)))
           (svex-envlists-ovtestsimilar (list (nth k envs)) '(nil)))
  :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)))
  :rule-classes nil))

(local (defthm fq468-rotary-scratch-legal-row-keeps-its-entire-address
  (and (implies (unsigned-byte-p 8 slot) (equal (4vec-part-select 0 8 slot) slot))
       (implies (unsigned-byte-p 7 slot) (equal (4vec-part-select 0 7 slot) slot)))
  :hints (("Goal"
           :in-theory (e/d (4vec-part-select 4vec-zero-ext 4vec-p-when-integerp 4vec->upper 4vec->lower
                            acl2::loghead-identity)
                           (loghead))))
  :rule-classes nil))

(defthm fq468-g50-accepted-rotary-normalizer-result-drives-its-indexed-q-or-k-write
  (let* ((outs (fq468-outputs envs initst))
         (rows (if (equal stage 4) 256 128)))
    (implies (and (member-equal stage '(4 5)) (natp slot) (< slot rows)
                  (unsigned-byte-p 16 mantissa)
                  (fq468-rotary-scratch-write-context stage slot k envs outs)
                  (equal (fq468-projection-write-pin 'result-valid k outs) 1)
                  (equal (fq468-projection-write-pin 'ready-seen k outs) 1)
                  (equal (fq468-projection-written-result k outs)
                         (list slot mantissa exponent (if (equal (+ 1 slot) rows) 1 0))))
             (and (equal (fq468-projection-scratch-port-pin 'q-write k outs) (if (equal stage 4) 1 0))
                  (equal (fq468-projection-scratch-port-pin 'k-write k outs) (if (equal stage 5) 1 0))
                  (equal (fq468-projection-scratch-port-pin 'v-write k outs) 0)
                  (if (equal stage 4)
                      (and (equal (fq468-projection-scratch-port-pin 'q-write-row k outs) slot)
                           (equal (fq468-projection-scratch-port-pin 'q-write-word k outs) mantissa))
                    (and (equal (fq468-projection-scratch-port-pin 'k-write-row k outs) slot)
                         (equal (fq468-projection-scratch-port-pin 'k-write-word k outs) mantissa))))))
  :hints (("Goal"
           :use (fq468-rotary-scratch-route-shares-the-write-observer
                 fq468-rotary-scratch-low-sample-has-no-overrides
                 fq468-rotary-scratch-legal-row-keeps-its-entire-address
                 (:instance fq468-g50-qkv-write-selects-the-qualified-normalized-result (base-cycle k))
                 (:instance fq468-g50-qkv-scratch-address-and-data-follow-the-normalizer (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-rotary-scratch-write-context fq468-projection-written-result
                            fq468-outputs fq468-clock fq468-projection-scratch-port-pin
                            fq468-projection-write-pin fq468-frame-buffer-pin unsigned-byte-p)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr
                            fq468-rotary-scratch-route-shares-the-write-observer
                            4vec-part-select 4vec-zero-ext loghead
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)
