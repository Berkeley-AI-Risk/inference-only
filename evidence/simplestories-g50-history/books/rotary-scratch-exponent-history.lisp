(in-package "SV")

(include-book "rotary-scratch-pair" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-scratch-exponent-hold" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-projection-scratch-state-pin (key k outs)
  (fq468-frame-buffer-pin (fq468-projection-scratch-state-fsm-output-map) key k outs))

(defund fq468-rotary-native-exponent-hold-clock (stage k envs outs)
  (let ((phase (fq468-projection-scratch-state-pin 'phase-seen k outs))
        (job (fq468-projection-scratch-state-pin 'stage-seen k outs))
        (rise (+ 1 k)))
    (and (fq468-clock (fq468-projection-scratch-state-fsm-constraints) k envs outs)
         (equal (fq468-projection-scratch-state-pin 'reset-seen k outs) 1)
         (equal (fq468-projection-scratch-state-pin 'rise-reset-seen rise outs) 1)
         (equal (fq468-projection-scratch-state-pin 'after-reset-seen (+ 2 k) outs) 1)
         (unsigned-byte-p 8 (fq468-rotary-native-selected-exponent stage k outs))
         (or (and (unsigned-byte-p 4 phase)
                  (unsigned-byte-p 5 job)
                  (not (and (equal phase 2) (equal job stage)))
                  (not (and (equal phase 3) (if (equal stage 1) (equal job 4) (not (equal job 4))))))
             (and (equal (fq468-projection-scratch-state-pin 'fire-seen k outs) 0)
                  (equal (fq468-projection-scratch-state-pin 'rise-fire-seen rise outs) 0)
                  (unsigned-byte-p 8 (fq468-projection-scratch-state-pin 'q-exp-seen k outs))
                  (unsigned-byte-p 8 (fq468-projection-scratch-state-pin 'k-exp-seen k outs))
                  (unsigned-byte-p 8 (fq468-projection-scratch-state-pin 'v-exp-seen k outs)))))))

(defthm fq468-g50-rotary-native-source-exponent-holds-on-the-qualified-clock
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (member-equal stage '(1 2))
                  (fq468-rotary-native-exponent-hold-clock stage k envs outs))
             (equal (fq468-rotary-native-selected-exponent stage (+ 2 k) outs)
                    (fq468-rotary-native-selected-exponent stage k outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-qkv-exponents-hold-without-a-normalizer-transfer
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-g50-projection-query-exponent-holds-in-other-stages
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-g50-projection-key-exponent-holds-in-other-stages
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-rotary-native-exponent-hold-clock fq468-rotary-native-selected-exponent
                            fq468-projection-scratch-state-pin fq468-rotary-native-operand-pin
                            fq468-frame-buffer-pin fq468-projection-scratch-state-fsm-output-map
                            fq468-rotary-scratch-operands-fsm-output-map fq468-outputs fq468-clock)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take
                            unsigned-byte-p lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-rotary-native-exponent-hold-window (n stage k envs outs)
  (if (zp n)
      t
    (and (fq468-rotary-native-exponent-hold-clock stage k envs outs)
         (fq468-rotary-native-exponent-hold-window (1- n) stage (+ 2 k) envs outs))))

(defthm fq468-g50-rotary-native-source-exponent-holds-through-the-qualified-window
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp k) (natp n) (member-equal stage '(1 2))
                  (fq468-rotary-native-exponent-hold-window n stage k envs outs))
             (equal (fq468-rotary-native-selected-exponent stage (+ k (* 2 n)) outs)
                    (fq468-rotary-native-selected-exponent stage k outs))))
  :hints (("Goal"
           :induct (fq468-rotary-native-exponent-hold-window n stage k envs (fq468-outputs envs initst))
           :in-theory (disable fq468-outputs fq468-rotary-native-selected-exponent
                               fq468-rotary-native-exponent-hold-clock)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq468-g50-rotary-native-source-exponent-holds-on-the-qualified-clock
           :do-not-induct t))
  :rule-classes nil)
