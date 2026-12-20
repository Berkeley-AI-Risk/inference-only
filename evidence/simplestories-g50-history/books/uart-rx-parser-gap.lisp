(in-package "SV")

(include-book "uart-rx-parser-contacts" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun fq468-uart-parser-live-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-uart-request-prefix-live-clock k envs outs)
         (fq468-uart-parser-live-window (1- n) (+ 2 k) envs outs))))

(local
 (defthm fq468-uart-live-parser-without-a-receiver-pulse-has-zero-valid
   (implies (and (fq468-uart-request-prefix-live-clock k envs outs)
                 (not (equal (nth 5 (fq468-uart-rx-state-at k outs)) 1)))
            (equal (fq468-uart-request-prefix-pin 'valid-seen k outs) 0))
   :hints (("Goal"
            :use fq468-g50-uart-parser-observes-the-physical-receivers-byte-and-valid-wires
            :in-theory (e/d (fq468-uart-request-prefix-live-clock unsigned-byte-p integer-range-p)
                            ((tau-system) fq468-uart-request-prefix-pin fq468-uart-rx-state-at nth))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defun fq468-uart-parser-gap-observation-induction (n k tick)
   (if (zp n)
       (+ k tick)
     (fq468-uart-parser-gap-observation-induction (1- n) (+ 2 k) (+ 1 tick)))))

(defthm fq468-g50-qualified-parser-clocks-without-receiver-pulses-form-a-request-gap
  (implies (and (natp n) (fq468-uart-parser-live-window n k envs outs)
                (equal (fq468-uart-request-prefix-pin 'valid-seen k outs) 0)
                (not (fq468-uart-rx-observed-byte-events (1- n) k tick outs)))
           (fq468-uart-request-gap-clocks n k envs outs))
  :hints (("Goal" :induct (fq468-uart-parser-gap-observation-induction n k tick)
           :in-theory (disable (tau-system) fq468-uart-request-prefix-live-clock
                               fq468-uart-request-prefix-pin fq468-uart-rx-state-at nth)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-uart-live-parser-without-a-receiver-pulse-has-zero-valid
                   (k (+ 2 k))))
           :expand ((fq468-uart-rx-observed-byte-events (1- n) k tick outs))
           :cases ((<= n 1))
           :do-not-induct t))
  :rule-classes nil)
