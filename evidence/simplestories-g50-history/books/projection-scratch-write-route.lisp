(in-package "SV")

(include-book "projection-scratch-ports-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-write-state" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-projection-scratch-port-pin (key k outs)
  (fq468-frame-buffer-pin (fq468-qkv-scratch-ports-fsm-output-map) key k outs))

(local (defthm fq468-projection-scratch-route-observes-the-physical-normalizer-output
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

(defthm fq468-g50-qkv-scratch-address-and-data-follow-the-normalizer
  (let ((cursor (fq468-projection-scratch-port-pin 'cursor-seen k outs))
        (word (fq468-projection-scratch-port-pin 'word-seen k outs)))
    (and (equal (fq468-projection-scratch-port-pin 'q-write-row k outs) (4vec-part-select 0 8 cursor))
         (equal (fq468-projection-scratch-port-pin 'k-write-row k outs) (4vec-part-select 0 7 cursor))
         (equal (fq468-projection-scratch-port-pin 'v-write-row k outs) (4vec-part-select 0 7 cursor))
         (equal (fq468-projection-scratch-port-pin 'q-write-word k outs) word)
         (equal (fq468-projection-scratch-port-pin 'k-write-word k outs) word)
         (equal (fq468-projection-scratch-port-pin 'v-write-word k outs) word)))
  :hints (("Goal"
           :in-theory (e/d (fq468-projection-scratch-port-pin fq468-frame-buffer-pin
                            fq468-qkv-scratch-ports-fsm-output-map lhs-eval-zx-of-cons lhs-eval-zx-of-nil
                            4vec-part-select 4vec-concat 4vec-zero-ext bitops::loghead-of-loghead-split)
                           (lhs-eval-zx nth loghead
                            fq468-projection-scratch-route-observes-the-physical-normalizer-output))))
  :rule-classes nil)

(defund fq468-projection-qkv-scratch-write-context (stage slot k envs outs)
  (and (fq468-clock (fq468-qkv-scratch-ports-fsm-constraints) k envs outs)
       (equal (fq468-projection-scratch-port-pin 'phase-seen k outs) 2)
       (equal (fq468-projection-scratch-port-pin 'stage-seen k outs) stage)
       (equal (fq468-projection-scratch-port-pin 'fault-seen k outs) 0)
       (equal (fq468-projection-scratch-port-pin 'clear-seen k outs) 0)
       (equal (fq468-projection-scratch-port-pin 'lock-seen k outs) 1)
       (equal (fq468-projection-scratch-port-pin 'cf-seen k outs) 0)
       (equal (fq468-projection-scratch-port-pin 'uf-seen k outs) 0)
       (equal (fq468-projection-scratch-port-pin 'cursor-seen k outs) slot)))

(local (defthm fq468-projection-scratch-low-sample-has-no-overrides
  (implies (and (natp k) (svex-envlists-ovtestsimilar (take 3 (nthcdr k envs)) '(nil nil nil)))
           (svex-envlists-ovtestsimilar (list (nth k envs)) '(nil)))
  :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)))
  :rule-classes nil))

(local (defthm fq468-projection-scratch-legal-address-needs-no-truncation
  (and (implies (unsigned-byte-p 8 slot) (equal (4vec-part-select 0 8 slot) slot))
       (implies (unsigned-byte-p 7 slot) (equal (4vec-part-select 0 7 slot) slot)))
  :hints (("Goal"
           :in-theory (e/d (4vec-part-select 4vec-zero-ext 4vec-p-when-integerp 4vec->upper 4vec->lower
                            acl2::loghead-identity)
                           (loghead))))
  :rule-classes nil))

(defthm fq468-g50-accepted-normalizer-result-drives-its-indexed-qkv-scratch-write
  (let* ((outs (fq468-outputs envs initst))
         (rows (if (equal stage 1) 256 128)))
    (implies (and (member-equal stage '(1 2 3)) (natp slot) (< slot rows)
                  (unsigned-byte-p 16 mantissa)
                  (fq468-projection-qkv-scratch-write-context stage slot k envs outs)
                  (equal (fq468-projection-write-pin 'result-valid k outs) 1)
                  (equal (fq468-projection-write-pin 'ready-seen k outs) 1)
                  (equal (fq468-projection-written-result k outs)
                         (list slot mantissa exponent (if (equal (+ 1 slot) rows) 1 0))))
             (and (equal (fq468-projection-scratch-port-pin 'q-write k outs) (if (equal stage 1) 1 0))
                  (equal (fq468-projection-scratch-port-pin 'k-write k outs) (if (equal stage 2) 1 0))
                  (equal (fq468-projection-scratch-port-pin 'v-write k outs) (if (equal stage 3) 1 0))
                  (case stage
                    (1 (and (equal (fq468-projection-scratch-port-pin 'q-write-row k outs) slot)
                            (equal (fq468-projection-scratch-port-pin 'q-write-word k outs) mantissa)))
                    (2 (and (equal (fq468-projection-scratch-port-pin 'k-write-row k outs) slot)
                            (equal (fq468-projection-scratch-port-pin 'k-write-word k outs) mantissa)))
                    (otherwise (and (equal (fq468-projection-scratch-port-pin 'v-write-row k outs) slot)
                                    (equal (fq468-projection-scratch-port-pin 'v-write-word k outs) mantissa)))))))
  :hints (("Goal"
           :use (fq468-projection-scratch-route-observes-the-physical-normalizer-output
                 fq468-projection-scratch-low-sample-has-no-overrides
                 fq468-projection-scratch-legal-address-needs-no-truncation
                 (:instance fq468-g50-qkv-write-selects-the-qualified-normalized-result (base-cycle k))
                 (:instance fq468-g50-qkv-scratch-address-and-data-follow-the-normalizer (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-projection-qkv-scratch-write-context fq468-projection-written-result
                            fq468-outputs fq468-clock fq468-projection-scratch-port-pin
                            fq468-projection-write-pin fq468-frame-buffer-pin
                            unsigned-byte-p)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr
                            fq468-projection-scratch-route-observes-the-physical-normalizer-output
                            4vec-part-select 4vec-zero-ext loghead
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)
