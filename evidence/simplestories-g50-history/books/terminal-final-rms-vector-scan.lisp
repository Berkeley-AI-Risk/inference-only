(in-package "SV")

(include-book "terminal-final-rms-vector-image" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "final-rms-square-scan" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

(local
 (defthm fq468-final-rms-packed-prefix-selects-the-indexed-word
   (implies (and (natp row) (natp n) (< row n))
            (equal (loghead 16 (logtail (* 16 (- (1- n) row))
                                        (fq468-final-rms-pack-vector-prefix n frame)))
                   (loghead 16 (nth row frame))))
   :hints (("Goal"
            :induct (fq468-final-rms-pack-vector-prefix n frame)
            :in-theory (disable loghead logtail logapp nth)
            :do-not '(generalize eliminate-destructors))
           ("Subgoal *1/2"
            :cases ((equal row (1- n)))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-final-rms-packed-frame-is-read-in-row-order
  (implies (unsigned-byte-p 8 row)
           (equal (frsa-word (fq468-final-rms-pack-vector-prefix 256 frame) row)
                  (loghead 16 (nth row frame))))
  :hints (("Goal"
           :use ((:instance fq468-final-rms-packed-prefix-selects-the-indexed-word (n 256))
                 (:instance bitops::logtail-of-ash (bitops::sh1 0) (bitops::sh2 (* 16 (- 255 row)))
                            (bitops::x (fq468-final-rms-pack-vector-prefix 256 frame))))
           :in-theory (e/d (frsa-word unsigned-byte-p integer-range-p)
                           (fq468-final-rms-pack-vector-prefix loghead logtail ash nth))
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq468-final-rms-model-row-is-a-signed-sixteen-bit-word
   (implies (and (acl2::rp-capturable-mantissas frame)
                 (natp row) (< row (len frame)))
            (signed-byte-p 16 (nth row frame)))
   :hints (("Goal"
            :induct (nth row frame)
            :in-theory (enable nth acl2::rp-capturable-mantissas acl2::ssv-i16-p signed-byte-p integer-range-p)
            :do-not '(generalize eliminate-destructors)))
   :rule-classes nil))

(local
 (defun fq468-final-rms-sequence-index-induct (j n lane)
   (if (zp j)
       (list n lane)
     (fq468-final-rms-sequence-index-induct (1- j) (1- n) (+ 1 lane)))))

(local
 (defthm fq468-final-rms-square-sequence-indexes-the-packed-memory
   (implies (and (natp j) (natp lane) (< j n) (integerp n))
            (equal (nth j (frrf-words n lane mem))
                   (logext 16 (frsa-word mem (+ lane j)))))
   :hints (("Goal"
            :induct (fq468-final-rms-sequence-index-induct j n lane)
            :in-theory (e/d (frrf-words nth) (frsa-word logext))
            :do-not '(generalize eliminate-destructors))
           ("Subgoal *1/1" :expand ((frrf-words n lane mem)) :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-readback-has-the-same-modeled-word-at-every-row
   (implies (and (acl2::rp-capturable-mantissas frame)
                 (equal (len frame) 256)
                 (natp row) (< row 256))
            (equal (nth row (frrf-words 256 0 (fq468-final-rms-pack-vector-prefix 256 frame)))
                   (nth row frame)))
   :hints (("Goal"
            :use ((:instance fq468-final-rms-square-sequence-indexes-the-packed-memory
                             (j row) (lane 0) (n 256) (mem (fq468-final-rms-pack-vector-prefix 256 frame)))
                  fq468-final-rms-model-row-is-a-signed-sixteen-bit-word
                  fq468-final-rms-packed-frame-is-read-in-row-order)
            :in-theory (disable frsa-word frrf-words fq468-final-rms-pack-vector-prefix
                                acl2::rp-capturable-mantissas loghead logext nth)
            :do-not-induct t))))

(local
 (defthm fq468-final-rms-packed-frame-decodes-to-the-model
   (implies (and (acl2::rp-capturable-mantissas frame)
                 (true-listp frame) (equal (len frame) 256))
            (equal (frrf-words 256 0 (fq468-final-rms-pack-vector-prefix 256 frame)) frame))
   :hints (("Goal"
            :in-theory (e/d (fq468-final-rms-readback-has-the-same-modeled-word-at-every-row)
                            (frrf-words fq468-final-rms-pack-vector-prefix
                             acl2::rp-capturable-mantissas nth len))
            :do-not-induct t)
           (acl2::equal-by-nths-hint))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-square-view-observes-the-loaded-vector
   (let ((ingress (fq468-final-rms-input-edge-fsm-output-map))
         (vector (fq468-final-rms-vector-ram-fsm-output-map)))
     (and (equal (frst-pin 'phase-seen k outs) (fq468-projection-tile-pin 'phase-seen ingress k outs))
          (equal (frst-pin 'idx-seen k outs) (fq468-projection-tile-pin 'next-lane ingress k outs))
          (equal (frst-pin 'sum-seen k outs) (fq468-projection-tile-pin 'next-square-sum ingress k outs))
          (equal (frst-pin 'memory-seen k outs) (fq468-projection-tile-pin 'memory-seen vector k outs))))
   :hints (("Goal" :in-theory (enable frst-pin fq468-projection-tile-pin)))
   :rule-classes nil))

(defthm fq468-g50-final-rms-layer-five-load-and-scan-produce-the-model-square-sum
  (let* ((outs (fq468-outputs envs initst))
         (entry (+ 1024 k))
         (end (+ 2048 k))
         (memory (fq468-final-rms-pack-vector-prefix 256 frame)))
    (implies (and (natp k) (acl2::rp-capturable-mantissas frame)
                  (true-listp frame) (equal (len frame) 256)
                  (fq468-g50-final-rms-input-position 0 nil k outs)
                  (fq468-g50-final-rms-input-window 256 k envs outs)
                  (fq468-g50-layer-five-resident-frame 256 k frame outs)
                  (equal (frst-pin 'exponent-seen entry outs) exponent) (unsigned-byte-p 8 exponent)
                  (frsqs-window 256 entry envs outs))
             (and (frst-prep end (acl2::ssv-sum-squares frame) memory outs)
                  (equal (frst-pin 'exponent-seen end outs) exponent)
                  (equal (frsqs-records 256 entry outs) (frsqs-expected 256 0 0 memory)))))
  :hints (("Goal"
           :use (fq468-g50-final-rms-all-256-inputs-open-the-zeroed-square-scan
                 fq468-final-rms-packed-frame-decodes-to-the-model
                 (:instance fq468-g50-final-rms-resident-vector-is-the-exact-packed-frame
                            (k (+ 1024 k)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-final-rms-square-view-observes-the-loaded-vector
                            (k (+ 1024 k)) (outs (fq468-outputs envs initst)))
                 (:instance frsqs-capturable-256-board-words-give-the-scalar-sum
                            (k (+ 1024 k)) (mem (fq468-final-rms-pack-vector-prefix 256 frame))))
           :in-theory (e/d (fq468-outputs fq468-g50-final-rms-input-position frst-entry)
                           (fsm-eval g50-candidate-board-fsm fq468-projection-tile-pin frst-pin frst-prep
                            fq468-g50-final-rms-input-window fq468-g50-layer-five-resident-frame
                            fq468-g50-final-rms-vector-frame fq468-final-rms-pack-vector-prefix
                            acl2::rp-capturable-mantissas acl2::ssv-sum-squares
                            frsqs-window frsqs-records frsqs-expected frrf-words nth len
                            (:e fq468-final-rms-input-edge-fsm-output-map)
                            (:e fq468-final-rms-vector-ram-fsm-output-map)))
           :do-not-induct t))
  :rule-classes nil)
