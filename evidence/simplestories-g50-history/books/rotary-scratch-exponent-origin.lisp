(in-package "SV")

(include-book "rotary-scratch-exponent-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-scratch-indexed-transfer" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-rotary-native-final-projection-exponent-clock (stage k envs outs)
  (let ((rows (if (equal stage 1) 256 128))
        (rise (+ 1 k)))
    (and (fq468-clock (fq468-projection-scratch-state-fsm-constraints) k envs outs)
         (equal (fq468-projection-scratch-state-pin 'phase-seen k outs) 2)
         (equal (fq468-projection-scratch-state-pin 'stage-seen k outs) stage)
         (equal (fq468-projection-scratch-state-pin 'reset-seen k outs) 1)
         (equal (fq468-projection-scratch-state-pin 'rise-reset-seen rise outs) 1)
         (equal (fq468-projection-scratch-state-pin 'after-reset-seen (+ 2 k) outs) 1)
         (equal (fq468-projection-scratch-state-pin 'clear-seen k outs) 0)
         (equal (fq468-projection-scratch-state-pin 'rise-clear-seen rise outs) 0)
         (equal (fq468-projection-scratch-state-pin 'fault-seen k outs) 0)
         (equal (fq468-projection-scratch-state-pin 'cursor-seen k outs) (1- rows))
         (equal (fq468-projection-scratch-state-pin 'count-seen k outs) rows)
         (equal (fq468-projection-scratch-state-pin 'rise-count-seen rise outs) rows)
         (equal (fq468-projection-scratch-state-pin 'fire-seen k outs) 1)
         (equal (fq468-projection-scratch-state-pin 'rise-fire-seen rise outs) 1)
         (equal (fq468-projection-scratch-state-pin 'rise-valid-seen rise outs) 1)
         (equal (fq468-projection-scratch-state-pin 'rise-ready-seen rise outs) 1)
         (equal (fq468-projection-scratch-state-pin 'rise-row-seen rise outs) (1- rows))
         (equal (fq468-projection-scratch-state-pin 'rise-last-seen rise outs) 1)
         (equal (fq468-projection-scratch-state-pin 'rise-exp-seen rise outs)
                (fq468-projection-scratch-state-pin 'exp-seen k outs))
         (unsigned-byte-p 8 (fq468-projection-scratch-state-pin 'q-exp-seen k outs))
         (unsigned-byte-p 8 (fq468-projection-scratch-state-pin 'k-exp-seen k outs))
         (unsigned-byte-p 8 (fq468-projection-scratch-state-pin 'v-exp-seen k outs)))))

(defthm fq468-g50-rotary-native-final-projection-transfer-installs-the-frame-exponent
  (let ((outs (fq468-outputs envs initst))
        (last-slot (if (equal stage 1) 255 127)))
    (implies (and (member-equal stage '(1 2))
                  (unsigned-byte-p 8 exponent)
                  (fq468-rotary-native-final-projection-exponent-clock stage k envs outs)
                  (equal (fq468-projection-write-pin 'result-valid k outs) 1)
                  (equal (fq468-projection-write-pin 'ready-seen k outs) 1)
                  (equal (fq468-projection-written-result k outs) (list last-slot mantissa exponent 1)))
             (equal (fq468-rotary-native-selected-exponent stage (+ 2 k) outs) exponent)))
  :hints (("Goal"
           :use ((:instance fq468-g50-qkv-accepted-result-updates-the-scratch-cursor-and-exponent
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-rotary-native-final-projection-exponent-clock fq468-rotary-native-selected-exponent
                            fq468-projection-scratch-state-pin fq468-rotary-native-operand-pin fq468-frame-buffer-pin
                            fq468-projection-scratch-state-fsm-output-map fq468-rotary-scratch-operands-fsm-output-map
                            fq468-projection-write-pin fq468-projection-written-result
                            fq468-projection-normalizer-write-clock-fsm-output-map fq468-outputs fq468-clock)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take
                            unsigned-byte-p lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-rotary-native-source-exponent-comes-from-the-final-projection-transfer
  (let* ((outs (fq468-outputs envs initst))
         (rows (if (equal stage 1) 256 128))
         (accept (fq468-projection-write-accept-clock (1- rows) stalls write))
         (after (+ 2 accept)))
    (implies (and (member-equal stage '(1 2)) (natp write) (equal (len stalls) rows) (natp gap)
                  (fq468-projection-qkv-sampled-accepts stalls stage 0 write envs outs)
                  (fq468-projection-modeled-write-frame-transfers stalls 0 write rows exponent mantissas outs)
                  (fq468-rotary-native-final-projection-exponent-clock stage accept envs outs)
                  (fq468-rotary-native-exponent-hold-window gap stage after envs outs))
             (equal (fq468-rotary-native-selected-exponent stage (+ after (* 2 gap)) outs)
                    (loghead 8 exponent))))
  :hints (("Goal"
           :use ((:instance fq468-projection-indexed-normalizer-transfer-supplies-its-physical-scratch-sample
                   (start-slot 0) (offset (if (equal stage 1) 255 127))
                   (k write) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-rotary-native-final-projection-transfer-installs-the-frame-exponent
                   (k (fq468-projection-write-accept-clock (if (equal stage 1) 255 127) stalls write))
                   (mantissa (loghead 16 (nth (if (equal stage 1) 255 127) mantissas))) (exponent (loghead 8 exponent)))
                 (:instance fq468-g50-rotary-native-source-exponent-holds-through-the-qualified-window
                   (n gap) (k (+ 2 (fq468-projection-write-accept-clock
                                     (if (equal stage 1) 255 127) stalls write)))))
           :in-theory (disable fq468-outputs fq468-projection-write-accept-clock
                               fq468-projection-qkv-sampled-accepts fq468-projection-modeled-write-frame-transfers
                               fq468-rotary-native-exponent-hold-window fq468-rotary-native-selected-exponent
                               loghead nth unsigned-byte-p)
           :do-not-induct t))
  :rule-classes nil)
