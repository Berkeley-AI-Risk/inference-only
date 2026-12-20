(in-package "SV")

(include-book "embedding-frame-buffer-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-rms-exponent-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-rms-source-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-qkv-child-pin (key k outs)
  (fq468-frame-buffer-pin (fq468-terminal-head-job-fsm-output-map) key k outs))

(defun fq468-qkv-child-zero-pins (pins k outs)
  (if (endp pins)
      t
    (and (equal (fq468-qkv-child-pin (car pins) k outs) 0)
         (fq468-qkv-child-zero-pins (cdr pins) k outs))))

(defund fq468-qkv-child-clock (k envs outs)
  (and (fq468-clock (fq468-terminal-head-job-fsm-constraints) k envs outs)
       (equal (fq468-qkv-child-pin 'rl-seen k outs) 1)
       (equal (fq468-qkv-child-pin 'rr-seen (+ 1 k) outs) 1)
       (equal (fq468-qkv-child-pin 'ra-seen (+ 2 k) outs) 1)
       (equal (fq468-qkv-child-pin 'lock-seen k outs) 1)
       (fq468-qkv-child-zero-pins
        '(clear-seen up-seen fail-seen sf-seen ef-seen we-seen re-seen ge-seen sd-seen ed-seen) k outs)))

(defund fq468-qkv-child-start-clock (stage layer k envs outs)
  (and (fq468-qkv-child-clock k envs outs)
       (member-equal stage '(1 2 3))
       (natp layer) (< layer 6)
       (equal (fq468-qkv-child-pin 'phase-seen k outs) 0)
       (equal (fq468-qkv-child-pin 'start-seen k outs) 1)
       (equal (fq468-qkv-child-pin 'valid-seen k outs) 0)
       (equal (fq468-qkv-child-pin 'ol-seen k outs) layer)
       (equal (fq468-qkv-child-pin 'oj-seen k outs) (- stage 1))))

(local (defthm fq468-qkv-source-and-child-sample-the-same-offered-exponent
  (equal (fq468-qkv-child-pin 'oe-seen k outs)
         (fq468-frame-buffer-pin (fq468-qkv-rms-source-fsm-output-map) 'activation-exponent k outs))
  :hints (("Goal" :in-theory (e/d (fq468-qkv-child-pin fq468-frame-buffer-pin) (lhs-eval-zx nth))))
  :rule-classes nil))

(local (defthm fq468-qkv-child-next-sample-observes-the-captured-descriptor
  (let ((map (fq468-terminal-head-job-fsm-output-map)))
    (and (equal (fq468-frame-buffer-pin map 'next-exponent k outs) (fq468-qkv-child-pin 'exp-seen k outs))
         (equal (fq468-frame-buffer-pin map 'next-phase k outs) (fq468-qkv-child-pin 'phase-seen k outs))
         (equal (fq468-frame-buffer-pin map 'next-row k outs) (fq468-qkv-child-pin 'row-seen k outs))
         (equal (fq468-frame-buffer-pin map 'next-layer k outs) (fq468-qkv-child-pin 'layer-seen k outs))
         (equal (fq468-frame-buffer-pin map 'next-job k outs) (fq468-qkv-child-pin 'job-seen k outs))
         (equal (fq468-frame-buffer-pin map 'next-columns k outs) (fq468-qkv-child-pin 'cols-seen k outs))
         (equal (fq468-frame-buffer-pin map 'next-rows k outs) (fq468-qkv-child-pin 'rows-seen k outs))
         (equal (fq468-frame-buffer-pin map 'next-groups k outs) (fq468-qkv-child-pin 'groups-seen k outs))))
  :hints (("Goal" :in-theory (e/d (fq468-qkv-child-pin fq468-frame-buffer-pin) (lhs-eval-zx nth))))
  :rule-classes nil))

(defthm fq468-g50-qkv-child-start-captures-the-observed-rms-exponent
  (let* ((outs (fq468-outputs envs initst))
         (next (+ 2 k))
         (exponent (fq468-frame-buffer-pin (fq468-qkv-rms-source-fsm-output-map) 'activation-exponent k outs)))
    (implies (and (fq468-qkv-child-start-clock stage layer k envs outs)
                  (unsigned-byte-p 8 exponent))
             (and (equal (fq468-qkv-child-pin 'start-transfer k outs) 1)
                  (equal (fq468-qkv-child-pin 'phase-seen next outs) 1)
                  (equal (fq468-qkv-child-pin 'exp-seen next outs) exponent)
                  (equal (fq468-qkv-child-pin 'layer-seen next outs) layer)
                  (equal (fq468-qkv-child-pin 'job-seen next outs) (- stage 1))
                  (equal (fq468-qkv-child-pin 'cols-seen next outs) 256)
                  (equal (fq468-qkv-child-pin 'row-seen next outs) 0)
                  (equal (fq468-qkv-child-pin 'rows-seen next outs) (if (equal stage 1) 256 128))
                  (equal (fq468-qkv-child-pin 'groups-seen next outs) (if (equal stage 1) 4 2)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-qkv-start-latches-the-offered-exponent-and-descriptor
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-qkv-source-and-child-sample-the-same-offered-exponent
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-qkv-child-next-sample-observes-the-captured-descriptor
                   (k (+ 2 k)) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-qkv-child-start-clock fq468-qkv-child-clock fq468-qkv-child-zero-pins
                            fq468-qkv-child-pin fq468-clock fq468-outputs fq468-frame-buffer-pin
                            unsigned-byte-p integer-range-p)
                           (fsm-eval lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-qkv-child-descriptor (k outs)
  (list (fq468-qkv-child-pin 'exp-seen k outs)
        (fq468-qkv-child-pin 'layer-seen k outs)
        (fq468-qkv-child-pin 'job-seen k outs)
        (fq468-qkv-child-pin 'rows-seen k outs)
        (fq468-qkv-child-pin 'cols-seen k outs)
        (fq468-qkv-child-pin 'groups-seen k outs)))

(defund fq468-qkv-child-descriptor-known-p (descriptor)
  (and (unsigned-byte-p 8 (first descriptor))
       (unsigned-byte-p 3 (second descriptor))
       (unsigned-byte-p 4 (third descriptor))
       (unsigned-byte-p 13 (fourth descriptor))
       (unsigned-byte-p 10 (fifth descriptor))
       (unsigned-byte-p 7 (sixth descriptor))))

(defund fq468-qkv-descriptor-hold-clock (k envs outs)
  (let ((phase (fq468-qkv-child-pin 'phase-seen k outs)))
    (and (fq468-clock (fq468-terminal-head-job-fsm-constraints) k envs outs)
         (equal (fq468-qkv-child-pin 'rl-seen k outs) 1)
         (equal (fq468-qkv-child-pin 'rr-seen (+ 1 k) outs) 1)
         (equal (fq468-qkv-child-pin 'ra-seen (+ 2 k) outs) 1)
         (unsigned-byte-p 3 phase) (not (equal phase 0)))))

(defun fq468-qkv-descriptor-hold-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-qkv-descriptor-hold-clock k envs outs)
         (fq468-qkv-descriptor-hold-window (1- n) (+ 2 k) envs outs))))

(local (defthm fq468-qkv-active-projection-keeps-its-descriptor-on-one-clock
  (let* ((outs (fq468-outputs envs initst))
         (descriptor (fq468-qkv-child-descriptor k outs)))
    (implies (and (fq468-qkv-descriptor-hold-clock k envs outs)
                  (fq468-qkv-child-descriptor-known-p descriptor))
             (equal (fq468-qkv-child-descriptor (+ 2 k) outs) descriptor)))
  :hints (("Goal"
           :use ((:instance fq468-g50-head-projection-retains-the-latched-descriptor-outside-idle
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-qkv-descriptor-hold-clock fq468-qkv-child-descriptor
                            fq468-qkv-child-descriptor-known-p fq468-qkv-child-pin
                            fq468-frame-buffer-pin fq468-clock fq468-outputs)
                           (fsm-eval lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take unsigned-byte-p
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-qkv-active-projection-retains-its-descriptor-through-the-window
  (let* ((outs (fq468-outputs envs initst))
         (descriptor (fq468-qkv-child-descriptor k outs)))
    (implies (and (natp n) (natp k) (fq468-qkv-child-descriptor-known-p descriptor)
                  (fq468-qkv-descriptor-hold-window n k envs outs))
             (equal (fq468-qkv-child-descriptor (fq468-after-clocks n k) outs) descriptor)))
  :hints (("Goal"
           :induct (fq468-qkv-descriptor-hold-window n k envs (fq468-outputs envs initst))
           :in-theory (e/d (fq468-qkv-descriptor-hold-window fq468-after-clocks)
                           (fq468-outputs fq468-frame-buffer-sample-offset-is-linear
                            fq468-qkv-descriptor-hold-clock fq468-qkv-child-descriptor-known-p
                            fq468-qkv-child-descriptor))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq468-qkv-active-projection-keeps-its-descriptor-on-one-clock
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-live-qkv-descriptor-follows-the-accepted-job
  (let* ((outs (fq468-outputs envs initst))
         (first (+ 2 offer))
         (start (+ first (* 2 age)))
         (exp (fq468-frame-buffer-pin (fq468-qkv-rms-source-fsm-output-map) 'activation-exponent offer outs)))
    (implies (and (natp offer) (natp age)
                  (fq468-qkv-child-start-clock stage layer offer envs outs)
                  (unsigned-byte-p 8 exp)
                  (fq468-qkv-descriptor-hold-window age first envs outs))
             (equal (fq468-qkv-child-descriptor start outs)
                    (list exp layer (- stage 1) (if (equal stage 1) 256 128) 256
                          (if (equal stage 1) 4 2)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-qkv-child-start-captures-the-observed-rms-exponent (k offer))
                 (:instance fq468-g50-qkv-active-projection-retains-its-descriptor-through-the-window
                   (k (+ 2 offer)) (n age))
                 (:instance fq468-frame-buffer-sample-offset-is-linear (k (+ 2 offer)) (n age)))
           :in-theory (e/d (fq468-qkv-child-start-clock fq468-qkv-child-descriptor
                            fq468-qkv-child-descriptor-known-p unsigned-byte-p integer-range-p)
                           (fq468-outputs fq468-qkv-child-pin fq468-qkv-child-clock fq468-frame-buffer-pin
                            fq468-after-clocks fq468-frame-buffer-sample-offset-is-linear
                            fq468-qkv-descriptor-hold-window (:e fq468-qkv-rms-source-fsm-output-map)))
           :do-not-induct t))
  :rule-classes nil)
