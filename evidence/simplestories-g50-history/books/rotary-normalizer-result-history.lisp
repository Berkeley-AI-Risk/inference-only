(in-package "SV")

(include-book "rotary-normalizer-scratch-frame" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "rotary-normalizer-exponent-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "rotary-scratch-exponent-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-scratch-indexed-transfer" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-scratch-retention" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defun fq468-rotary-scratch-indexed-transfer-induction (offset stalls slot k)
  (if (or (zp offset) (endp stalls))
      (list slot k)
    (fq468-rotary-scratch-indexed-transfer-induction
     (1- offset) (cdr stalls) (+ 1 slot) (+ k 14 (* 2 (car stalls)))))))

(defthm fq468-rotary-indexed-modeled-transfer-supplies-the-scratch-sample
  (let* ((rows (if (equal stage 4) 256 128))
         (slot (+ start-slot offset))
         (accept (fq468-projection-write-accept-clock offset stalls k)))
    (implies (and (natp offset) (< offset (len stalls)) (natp start-slot) (natp k)
                  (fq468-rotary-scratch-sampled-accepts stalls stage start-slot k envs outs)
                  (fq468-projection-modeled-write-frame-transfers stalls start-slot k rows exponent mantissas outs))
             (and (natp accept)
                  (equal (fq468-projection-write-pin 'result-valid accept outs) 1)
                  (equal (fq468-projection-write-pin 'ready-seen accept outs) 1)
                  (equal (fq468-projection-written-result accept outs)
                         (list slot (loghead 16 (nth slot mantissas)) (loghead 8 exponent)
                               (if (equal (+ 1 slot) rows) 1 0)))
                  (fq468-rotary-scratch-write-context stage slot accept envs outs)
                  (fq468-projection-scratch-sampled-write
                   (fq468-rotary-scratch-output-map stage) (fq468-rotary-scratch-constraints stage)
                   (if (equal stage 4) 8 7) accept envs outs))))
  :hints (("Goal"
           :induct (fq468-rotary-scratch-indexed-transfer-induction offset stalls start-slot k)
           :in-theory (disable fq468-rotary-scratch-write-context fq468-projection-scratch-sampled-write
                               fq468-rotary-scratch-output-map fq468-rotary-scratch-constraints
                               fq468-projection-write-pin fq468-projection-written-result nth loghead)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/1"
           :expand ((:free (stage)
                     (fq468-rotary-scratch-sampled-accepts stalls stage start-slot k envs outs))
                    (:free (rows)
                     (fq468-projection-modeled-write-frame-transfers stalls start-slot k rows exponent mantissas outs)))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-rotary-exponent-write-clock (stage slot k envs outs)
  (let ((rows (if (equal stage 4) 256 128))
        (rise (+ 1 k)))
    (and (fq468-clock (fq468-projection-scratch-state-fsm-constraints) k envs outs)
         (equal (fq468-projection-scratch-state-pin 'phase-seen k outs) 3)
         (equal (fq468-projection-scratch-state-pin 'stage-seen k outs) stage)
         (equal (fq468-projection-scratch-state-pin 'reset-seen k outs) 1)
         (equal (fq468-projection-scratch-state-pin 'rise-reset-seen rise outs) 1)
         (equal (fq468-projection-scratch-state-pin 'after-reset-seen (+ 2 k) outs) 1)
         (equal (fq468-projection-scratch-state-pin 'clear-seen k outs) 0)
         (equal (fq468-projection-scratch-state-pin 'rise-clear-seen rise outs) 0)
         (equal (fq468-projection-scratch-state-pin 'fault-seen k outs) 0)
         (equal (fq468-projection-scratch-state-pin 'cursor-seen k outs) slot)
         (equal (fq468-projection-scratch-state-pin 'fire-seen k outs) 1)
         (equal (fq468-projection-scratch-state-pin 'rise-fire-seen rise outs) 1)
         (equal (fq468-projection-scratch-state-pin 'rise-valid-seen rise outs) 1)
         (equal (fq468-projection-scratch-state-pin 'rise-ready-seen rise outs) 1)
         (equal (fq468-projection-scratch-state-pin 'rise-row-seen rise outs) slot)
         (equal (fq468-projection-scratch-state-pin 'rise-last-seen rise outs)
                (if (equal (+ 1 slot) rows) 1 0))
         (equal (fq468-projection-scratch-state-pin 'rise-exp-seen rise outs)
                (fq468-projection-scratch-state-pin 'exp-seen k outs))
         (unsigned-byte-p 8 (fq468-projection-scratch-state-pin 'q-exp-seen k outs))
         (unsigned-byte-p 8 (fq468-projection-scratch-state-pin 'k-exp-seen k outs))
         (unsigned-byte-p 8 (fq468-projection-scratch-state-pin 'v-exp-seen k outs)))))

(defthm fq468-g50-rotary-accepted-transfer-installs-the-scratch-exponent
  (let ((outs (fq468-outputs envs initst))
        (rows (if (equal stage 4) 256 128)))
    (implies (and (member-equal stage '(4 5)) (natp slot) (< slot rows)
                  (unsigned-byte-p 8 exponent)
                  (fq468-rotary-exponent-write-clock stage slot k envs outs)
                  (equal (fq468-projection-write-pin 'result-valid k outs) 1)
                  (equal (fq468-projection-write-pin 'ready-seen k outs) 1)
                  (equal (fq468-projection-written-result k outs)
                         (list slot mantissa exponent (if (equal (+ 1 slot) rows) 1 0))))
             (equal (fq468-rotary-native-selected-exponent (- stage 3) (+ 2 k) outs) exponent)))
  :hints (("Goal"
           :use ((:instance fq468-g50-accepted-rotary-result-updates-the-scratch-cursor-and-exponent
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-rotary-exponent-write-clock fq468-rotary-native-selected-exponent
                            fq468-projection-scratch-state-pin fq468-rotary-native-operand-pin fq468-frame-buffer-pin
                            fq468-projection-scratch-state-fsm-output-map fq468-rotary-scratch-operands-fsm-output-map
                            fq468-projection-write-pin fq468-projection-written-result
                            fq468-projection-normalizer-write-clock-fsm-output-map fq468-outputs fq468-clock
                            unsigned-byte-p integer-range-p)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-rotary-final-transfer-supplies-the-retained-scratch-exponent
  (let* ((outs (fq468-outputs envs initst))
         (rows (if (equal stage 4) 256 128))
         (slot (1- rows))
         (accept (fq468-projection-write-accept-clock slot stalls write))
         (after (+ 2 accept)))
    (implies (and (member-equal stage '(4 5)) (natp write) (equal (len stalls) rows) (natp gap)
                  (fq468-rotary-scratch-sampled-accepts stalls stage 0 write envs outs)
                  (fq468-projection-modeled-write-frame-transfers stalls 0 write rows exponent mantissas outs)
                  (fq468-rotary-exponent-write-clock stage slot accept envs outs)
                  (fq468-rotary-native-exponent-hold-window gap (- stage 3) after envs outs))
             (equal (fq468-rotary-native-selected-exponent (- stage 3) (+ after (* 2 gap)) outs)
                    (loghead 8 exponent))))
  :hints (("Goal"
           :use ((:instance fq468-rotary-indexed-modeled-transfer-supplies-the-scratch-sample
                   (start-slot 0) (offset (if (equal stage 4) 255 127))
                   (k write) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-rotary-accepted-transfer-installs-the-scratch-exponent
                   (slot (if (equal stage 4) 255 127))
                   (k (fq468-projection-write-accept-clock (if (equal stage 4) 255 127) stalls write))
                   (mantissa (loghead 16 (nth (if (equal stage 4) 255 127) mantissas))) (exponent (loghead 8 exponent)))
                 (:instance fq468-g50-rotary-native-source-exponent-holds-through-the-qualified-window
                   (stage (- stage 3)) (n gap)
                   (k (+ 2 (fq468-projection-write-accept-clock (if (equal stage 4) 255 127) stalls write)))))
           :in-theory (e/d (bitops::unsigned-byte-p-of-loghead)
                           (fq468-outputs fq468-projection-write-accept-clock fq468-rotary-scratch-sampled-accepts
                            fq468-projection-modeled-write-frame-transfers fq468-rotary-exponent-write-clock
                            fq468-rotary-native-exponent-hold-window fq468-rotary-native-selected-exponent
                            fq468-projection-written-result fq468-projection-write-pin loghead nth unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-rotary-role-selects-the-same-physical-q-or-k-memory
  (implies (member-equal stage '(4 5))
           (equal (fq468-rotary-scratch-output-map stage)
                  (fq468-projection-qkv-scratch-map (- stage 3))))
  :hints (("Goal" :in-theory (enable fq468-rotary-scratch-output-map fq468-projection-qkv-scratch-map)))))

(local (defthm fq468-rotary-qualified-scratch-read-delivers-the-indexed-cell
  (let* ((outs (fq468-outputs envs initst))
         (map (fq468-rotary-scratch-output-map stage))
         (rows (if (equal stage 4) 256 128))
         (before (fq468-projection-scratch-indexed-cell map rows slot k outs)))
    (implies (and (natp k) (member-equal stage '(4 5))
                  (fq468-projection-qkv-scratch-indexed-read-clock (- stage 3) slot k envs outs)
                  (integerp before))
             (equal (fq468-frame-buffer-pin map 'next-read-word (+ 2 k) outs) before)))
  :hints (("Goal"
           :use (fq468-projection-query-scratch-sampled-cell-read
                 fq468-projection-key-scratch-sampled-cell-read)
           :in-theory (e/d (fq468-projection-qkv-scratch-indexed-read-clock fq468-rotary-scratch-output-map
                            fq468-projection-qkv-scratch-map fq468-projection-qkv-scratch-constraints)
                           (fq468-outputs fq468-projection-scratch-sampled-read fq468-projection-scratch-indexed-cell
                            fq468-frame-buffer-pin unsigned-byte-p 4vec->upper 4vec->lower))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-rotary-scratch-read-returns-the-retained-normalizer-mantissa
  (let* ((outs (fq468-outputs envs initst))
         (map (fq468-rotary-scratch-output-map stage))
         (rows (if (equal stage 4) 256 128))
         (accept (fq468-projection-write-accept-clock slot stalls write))
         (read (+ 2 accept (* 2 gap))))
    (implies (and (member-equal stage '(4 5)) (natp write) (natp slot) (< slot rows)
                  (equal (len stalls) rows) (natp gap)
                  (fq468-rotary-scratch-sampled-accepts stalls stage 0 write envs outs)
                  (fq468-projection-modeled-write-frame-transfers stalls 0 write rows exponent mantissas outs)
                  (fq468-projection-qkv-scratch-cell-hold-window gap (- stage 3) slot (+ 2 accept) envs outs)
                  (fq468-projection-qkv-scratch-indexed-read-clock (- stage 3) slot read envs outs))
             (equal (fq468-frame-buffer-pin map 'next-read-word (+ 2 read) outs)
                    (loghead 16 (nth slot mantissas)))))
  :hints (("Goal"
           :use ((:instance fq468-rotary-indexed-modeled-transfer-supplies-the-scratch-sample
                   (start-slot 0) (offset slot) (k write) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-accepted-rotary-normalization-stores-the-indexed-scratch-cell
                   (k (fq468-projection-write-accept-clock slot stalls write))
                   (mantissa (loghead 16 (nth slot mantissas))) (exponent (loghead 8 exponent)))
                 (:instance fq468-g50-projection-qkv-scratch-cell-survives-qualified-hold-window
                   (stage (- stage 3)) (n gap) (k (+ 2 (fq468-projection-write-accept-clock slot stalls write))))
                 (:instance fq468-rotary-qualified-scratch-read-delivers-the-indexed-cell
                   (k (+ 2 (fq468-projection-write-accept-clock slot stalls write) (* 2 gap)))))
           :in-theory (e/d (bitops::unsigned-byte-p-of-loghead)
                           (fq468-outputs fq468-projection-write-accept-clock fq468-rotary-scratch-sampled-accepts
                            fq468-projection-modeled-write-frame-transfers fq468-projection-scratch-indexed-cell
                            fq468-projection-qkv-scratch-cell-hold-window fq468-projection-qkv-scratch-indexed-read-clock
                            fq468-projection-qkv-scratch-map fq468-rotary-scratch-output-map
                            fq468-rotary-scratch-constraints fq468-rotary-scratch-write-context
                            fq468-projection-scratch-sampled-write fq468-frame-buffer-pin
                            fq468-projection-written-result fq468-projection-write-pin loghead nth unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)
