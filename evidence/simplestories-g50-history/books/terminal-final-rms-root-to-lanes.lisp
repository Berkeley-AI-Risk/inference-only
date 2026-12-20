(in-package "SV")

(include-book "terminal-final-rms-lane" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-g50-final-rms-layer-five-source-window (k words envs outs)
  (let* ((edge (fq468-final-rms-input-edge-fsm-output-map))
         (exponent (fq468-projection-tile-pin 'exp-seen edge k outs))
         (capture (+ 2 k))
         (scan (+ 1024 capture))
         (prep (+ 1024 scan)))
    (and (natp k)
         (fq468-g50-final-rms-input-live k envs outs)
         (equal (fq468-projection-tile-pin 'shell-seen edge k outs) 11)
         (equal (fq468-projection-tile-pin 'phase-seen edge k outs) 0)
         (equal (fq468-projection-tile-pin 'hidden-seen edge k outs) 1)
         (equal (fq468-projection-tile-pin 'elapsed-seen edge k outs) 0)
         (unsigned-byte-p 8 exponent) (signed-byte-p 6 (logext 8 exponent))
         (acl2::rp-capturable-mantissas words) (true-listp words) (equal (len words) 256)
         (fq468-g50-layer-five-resident-frame 256 capture words outs)
         (fq468-g50-final-rms-input-window 256 capture envs outs)
         (fq468-g50-final-rms-scale-window 256 capture envs outs)
         (frsqs-window 256 scan envs outs)
         (fqrj-service prep envs outs)
         (fqrf-idle prep outs))))

(local
 (defthm fq468-final-rms-dividers-observe-the-scanned-frame-and-stored-root
   (and (equal (fqdf-p 'memory-seen k outs) (frst-pin 'memory-seen k outs))
        (equal (fqdf-p 'den-seen k outs) (fqrf-p 'next-root k outs)))
   :hints (("Goal" :in-theory (enable fqdf-p frst-pin fqrf-p)))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-packed-words-fit-the-vector-ram
   (implies (natp n)
            (unsigned-byte-p (* 16 n) (fq468-final-rms-pack-vector-prefix n words)))
   :hints (("Goal" :induct (fq468-final-rms-pack-vector-prefix n words)
            :in-theory (e/d (fq468-final-rms-pack-vector-prefix bitops::unsigned-byte-p-of-logapp)
                            (logapp loghead nth))))))

(defthm fq468-g50-final-rms-layer-five-load-supplies-the-modeled-divider-frame
  (let* ((outs (fq468-outputs envs initst))
         (edge (fq468-final-rms-input-edge-fsm-output-map))
         (exponent (fq468-projection-tile-pin 'exp-seen edge k outs))
         (prep (+ 2050 k))
         (frame (cons (logext 8 exponent) words)))
    (implies (fq468-g50-final-rms-layer-five-source-window k words envs outs)
             (fq468-g50-final-rms-modeled-vector-and-root prep frame outs)))
  :hints (("Goal"
           :use (fq468-g50-final-rms-layer-five-frame-determines-the-physical-root
                 fq468-g50-final-rms-start-opens-capture-with-the-layer-five-exponent
                 (:instance fq468-g50-final-rms-input-window-retains-the-start-exponent
                            (n 256) (row 0) (k (+ 2 k)) (frame words)
                            (exponent (fq468-projection-tile-pin 'exp-seen
                                       (fq468-final-rms-input-edge-fsm-output-map) k (fq468-outputs envs initst))))
                 (:instance fq468-g50-final-rms-layer-five-load-and-scan-produce-the-model-square-sum
                            (k (+ 2 k)) (frame words)
                            (exponent (fq468-projection-tile-pin 'exp-seen
                                       (fq468-final-rms-input-edge-fsm-output-map) k (fq468-outputs envs initst))))
                 (:instance fq468-final-rms-dividers-observe-the-scanned-frame-and-stored-root
                            (k (+ 2050 k)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-final-rms-dividers-observe-the-scanned-frame-and-stored-root
                            (k (+ 2102 k)) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-g50-final-rms-layer-five-source-window
                            fq468-g50-final-rms-modeled-vector-and-root frst-prep)
                           (fq468-outputs fsm-eval g50-candidate-board-fsm fq468-projection-tile-pin
                            fqdf-p fqrf-p fqrf-idle fqrj-service frst-pin frsqs-window
                            fq468-final-rms-pack-vector-prefix fq468-g50-final-rms-input-live
                            fq468-g50-layer-five-resident-frame fq468-g50-final-rms-input-position
                            fq468-g50-final-rms-input-window fq468-g50-final-rms-scale-window
                            acl2::rp-capturable-mantissas acl2::ssv-sum-squares acl2::ssv-rms-radicand
                            acl2::ssv-isqrt logext unsigned-byte-p signed-byte-p))
           :do-not-induct t))
  :rule-classes nil)
