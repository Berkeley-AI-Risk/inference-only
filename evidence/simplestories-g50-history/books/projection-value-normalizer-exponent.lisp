(in-package "SV")

(include-book "rotary-scratch-exponent-origin" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthm fq468-g50-final-value-transfer-installs-the-scratch-exponent
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (unsigned-byte-p 8 exponent)
                  (fq468-rotary-native-final-projection-exponent-clock 3 k envs outs)
                  (equal (fq468-projection-write-pin 'result-valid k outs) 1)
                  (equal (fq468-projection-write-pin 'ready-seen k outs) 1)
                  (equal (fq468-projection-written-result k outs) (list 127 mantissa exponent 1)))
             (equal (fq468-projection-scratch-state-pin 'v-exp-seen (+ 2 k) outs) exponent)))
  :hints (("Goal"
           :use ((:instance fq468-g50-qkv-accepted-result-updates-the-scratch-cursor-and-exponent
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-rotary-native-final-projection-exponent-clock fq468-projection-scratch-state-pin
                            fq468-frame-buffer-pin fq468-projection-scratch-state-fsm-output-map
                            fq468-projection-write-pin fq468-projection-written-result
                            fq468-projection-normalizer-write-clock-fsm-output-map fq468-outputs fq468-clock)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take
                            unsigned-byte-p lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil))

(defund fq468-value-exponent-hold-clock (k envs outs)
  (let ((phase (fq468-projection-scratch-state-pin 'phase-seen k outs))
        (stage (fq468-projection-scratch-state-pin 'stage-seen k outs)))
    (and (fq468-clock (fq468-projection-scratch-state-fsm-constraints) k envs outs)
         (equal (fq468-projection-scratch-state-pin 'reset-seen k outs) 1)
         (equal (fq468-projection-scratch-state-pin 'rise-reset-seen (+ 1 k) outs) 1)
         (equal (fq468-projection-scratch-state-pin 'after-reset-seen (+ 2 k) outs) 1)
         (unsigned-byte-p 4 phase) (unsigned-byte-p 5 stage)
         (unsigned-byte-p 8 (fq468-projection-scratch-state-pin 'v-exp-seen k outs))
         (not (and (equal phase 2) (equal stage 3))))))

(local (defthm fq468-g50-value-scratch-exponent-holds-across-other-live-stages
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-value-exponent-hold-clock k envs outs)
             (equal (fq468-projection-scratch-state-pin 'v-exp-seen (+ 2 k) outs)
                    (fq468-projection-scratch-state-pin 'v-exp-seen k outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-projection-value-exponent-holds-in-other-stages
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-value-exponent-hold-clock fq468-projection-scratch-state-pin
                            fq468-frame-buffer-pin fq468-projection-scratch-state-fsm-output-map
                            fq468-outputs fq468-clock)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take
                            unsigned-byte-p lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil))

(defun fq468-value-exponent-hold-window (clocks k envs outs)
  (if (zp clocks)
      t
    (and (fq468-value-exponent-hold-clock k envs outs)
         (fq468-value-exponent-hold-window (1- clocks) (+ 2 k) envs outs))))

(defthm fq468-g50-value-scratch-exponent-survives-the-qualified-stage-window
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp k) (natp clocks) (fq468-value-exponent-hold-window clocks k envs outs))
             (equal (fq468-projection-scratch-state-pin 'v-exp-seen (+ k (* 2 clocks)) outs)
                    (fq468-projection-scratch-state-pin 'v-exp-seen k outs))))
  :hints (("Goal"
           :induct (fq468-value-exponent-hold-window clocks k envs (fq468-outputs envs initst))
           :in-theory (disable fq468-outputs fq468-projection-scratch-state-pin fq468-value-exponent-hold-clock)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq468-g50-value-scratch-exponent-holds-across-other-live-stages
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-value-frame-final-transfer-supplies-its-retained-exponent
  (let* ((outs (fq468-outputs envs initst))
         (accept (fq468-projection-write-accept-clock 127 stalls write))
         (after (+ 2 accept)))
    (implies (and (natp write) (equal (len stalls) 128) (natp gap)
                  (fq468-projection-qkv-sampled-accepts stalls 3 0 write envs outs)
                  (fq468-projection-modeled-write-frame-transfers stalls 0 write 128 exponent mantissas outs)
                  (fq468-rotary-native-final-projection-exponent-clock 3 accept envs outs)
                  (fq468-value-exponent-hold-window gap after envs outs))
             (equal (fq468-projection-scratch-state-pin 'v-exp-seen (+ after (* 2 gap)) outs)
                    (loghead 8 exponent))))
  :hints (("Goal"
           :use ((:instance fq468-projection-indexed-normalizer-transfer-supplies-its-physical-scratch-sample
                   (stage 3) (start-slot 0) (offset 127) (k write) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-final-value-transfer-installs-the-scratch-exponent
                   (k (fq468-projection-write-accept-clock 127 stalls write))
                   (mantissa (loghead 16 (nth 127 mantissas))) (exponent (loghead 8 exponent)))
                 (:instance fq468-g50-value-scratch-exponent-survives-the-qualified-stage-window
                   (clocks gap) (k (+ 2 (fq468-projection-write-accept-clock 127 stalls write)))))
           :in-theory (e/d (bitops::unsigned-byte-p-of-loghead)
                           (fq468-outputs fq468-projection-write-accept-clock fq468-projection-qkv-sampled-accepts
                            fq468-projection-modeled-write-frame-transfers fq468-value-exponent-hold-window
                            fq468-rotary-native-final-projection-exponent-clock fq468-projection-scratch-state-pin
                            fq468-projection-written-result fq468-projection-write-pin loghead nth unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)
