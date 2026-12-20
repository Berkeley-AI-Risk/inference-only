(in-package "SV")

(include-book "uart-request-prefix-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-tile-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "q-operand-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-uart-request-prefix-pin (name k outs)
  (fq468-projection-tile-pin name (fq468-uart-request-prefix-ports-fsm-output-map) k outs))

(defund fq468-uart-request-prefix-at (k outs)
  (list (fq468-uart-request-prefix-pin 'index-seen k outs)
        (fq468-uart-request-prefix-pin 'crc-seen k outs)
        (fq468-uart-request-prefix-pin 'opcode-seen k outs)
        (fq468-uart-request-prefix-pin 'low-seen k outs)
        (fq468-uart-request-prefix-pin 'high-seen k outs)))

(defund fq468-uart-request-prefix-sampled-clock (reset k envs outs)
  (and (fq468-clock (fq468-uart-request-prefix-ports-fsm-constraints) k envs outs)
       (equal (lhs-eval-zx '("reset_n_i") (nth k envs)) reset)
       (equal (lhs-eval-zx '("reset_n_i") (nth (+ 1 k) envs)) reset)
       (equal (lhs-eval-zx '("reset_n_i") (nth (+ 2 k) envs)) reset)))

(defund fq468-uart-request-prefix-live-clock (k envs outs)
  (and (fq468-uart-request-prefix-sampled-clock 1 k envs outs)
       (unsigned-byte-p 3 (fq468-uart-request-prefix-pin 'phase-seen k outs))
       (unsigned-byte-p 1 (fq468-uart-request-prefix-pin 'pending-seen k outs))
       (unsigned-byte-p 1 (fq468-uart-request-prefix-pin 'result-seen k outs))
       (unsigned-byte-p 1 (fq468-uart-request-prefix-pin 'valid-seen k outs))
       (unsigned-byte-p 8 (fq468-uart-request-prefix-pin 'byte-seen k outs))
       (unsigned-byte-p 3 (fq468-uart-request-prefix-pin 'index-seen k outs))
       (unsigned-byte-p 8 (fq468-uart-request-prefix-pin 'crc-seen k outs))
       (unsigned-byte-p 8 (fq468-uart-request-prefix-pin 'opcode-seen k outs))
       (unsigned-byte-p 8 (fq468-uart-request-prefix-pin 'low-seen k outs))
       (unsigned-byte-p 8 (fq468-uart-request-prefix-pin 'high-seen k outs))))

(defthm fq468-g50-sampled-reset-starts-with-an-empty-uart-request-prefix
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-uart-request-prefix-sampled-clock 0 k envs outs)
             (equal (fq468-uart-request-prefix-at (+ 2 k) outs) '(0 0 0 0 0))))
  :hints (("Goal"
           :use ((:instance fq468-g50-uart-bridge-reset-empties-the-request-prefix
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-uart-request-prefix-at fq468-uart-request-prefix-pin
                            fq468-uart-request-prefix-sampled-clock fq468-clock fq468-outputs fq468-projection-tile-pin
                            (:e fq468-uart-request-prefix-ports-fsm-output-map))
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-native-uart-request-prefix-follows-the-receiver-byte-on-the-actual-clock
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-uart-request-prefix-live-clock k envs outs)
             (equal (fq468-uart-request-prefix-at (+ 2 k) outs)
                    (fq468-uart-request-prefix-step
                     (fq468-uart-request-prefix-pin 'phase-seen k outs)
                     (fq468-uart-request-prefix-pin 'pending-seen k outs)
                     (fq468-uart-request-prefix-pin 'result-seen k outs)
                     (fq468-uart-request-prefix-pin 'valid-seen k outs)
                     (fq468-uart-request-prefix-pin 'byte-seen k outs)
                     (fq468-uart-request-prefix-pin 'index-seen k outs)
                     (fq468-uart-request-prefix-pin 'crc-seen k outs)
                     (fq468-uart-request-prefix-pin 'opcode-seen k outs)
                     (fq468-uart-request-prefix-pin 'low-seen k outs)
                     (fq468-uart-request-prefix-pin 'high-seen k outs)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-uart-bridge-accumulates-the-request-bytes-and-crc
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-uart-request-prefix-at fq468-uart-request-prefix-pin
                            fq468-uart-request-prefix-live-clock fq468-uart-request-prefix-sampled-clock
                            fq468-clock fq468-outputs fq468-projection-tile-pin
                            (:e fq468-uart-request-prefix-ports-fsm-output-map))
                           ((tau-system) fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-uart-request-gap-clocks (n k envs outs)
  (if (zp n)
      t
    (and (fq468-uart-request-prefix-live-clock k envs outs)
         (equal (fq468-uart-request-prefix-pin 'valid-seen k outs) 0)
         (fq468-uart-request-gap-clocks (1- n) (+ 2 k) envs outs))))

(defthm fq468-g50-the-uart-request-prefix-survives-arbitrary-qualified-gaps-between-bytes
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp k) (natp n) (fq468-uart-request-gap-clocks n k envs outs))
             (equal (fq468-uart-request-prefix-at (+ k (* 2 n)) outs)
                    (fq468-uart-request-prefix-at k outs))))
  :hints (("Goal"
           :induct (fq468-uart-request-gap-clocks n k envs (fq468-outputs envs initst))
           :in-theory (disable (tau-system) fq468-outputs fq468-uart-request-prefix-live-clock
                               fq468-uart-request-prefix-at fq468-uart-request-prefix-pin)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq468-g50-native-uart-request-prefix-follows-the-receiver-byte-on-the-actual-clock
           :in-theory (e/d (fq468-uart-request-prefix-step fq468-uart-request-prefix-at)
                           ((tau-system) fq468-outputs fq468-uart-request-prefix-pin
                            fq468-uart-request-prefix-live-clock fq468-uart-crc-byte))
           :do-not-induct t))
  :rule-classes nil)
