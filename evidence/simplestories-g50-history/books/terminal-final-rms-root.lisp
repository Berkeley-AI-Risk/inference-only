(in-package "SV")

(include-book "terminal-final-rms-vector-scan" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-final-rms-capture-scale" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "final-rms-root-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthm fq468-final-rms-root-observes-the-square-accumulation
   (and (equal (fqrf-p 'phase-seen k outs) (frst-pin 'phase-seen k outs))
        (equal (fqrf-p 'total-seen k outs) (frst-pin 'sum-seen k outs))
        (equal (fqrf-p 'ex-seen k outs) (frst-pin 'exponent-seen k outs)))
   :hints (("Goal" :in-theory (enable fqrf-p frst-pin)))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-square-sum-selects-the-model-radicand
   (let* ((sum (acl2::ssv-sum-squares words))
          (scale (logext 8 exponent))
          (radicand (acl2::ssv-rms-radicand (cons scale words))))
     (implies (and (acl2::rp-capturable-mantissas words) (equal (len words) 256)
                   (unsigned-byte-p 8 exponent) (<= -32 scale) (<= scale 31))
              (and (equal (fqrf-bitrad sum scale) radicand)
                   (unsigned-byte-p 38 sum) (posp radicand) (unsigned-byte-p 45 radicand))))
   :hints (("Goal"
            :use ((:instance acl2::rp-capturable-256-squares-fit (acl2::xs words))
                  (:instance fqrf-physical-radicand-domain (s (acl2::ssv-sum-squares words)) (ex exponent))
                  (:instance qrm-radicand-at-a-256-row-frame (frame (cons (logext 8 exponent) words)))
                  (:instance qrm-rne-and-epsilon-are-the-scalar-operands
                             (s (acl2::ssv-sum-squares words)) (e (logext 8 exponent))))
            :in-theory (e/d (fqrf-bitrad)
                            (acl2::ssv-sum-squares acl2::ssv-rms-radicand acl2::rp-capturable-mantissas
                             acl2::rp-mean-bits acl2::rp-epsilon-by-exponent acl2::ssv-rne-div
                             acl2::cr-epsilon logext unsigned-byte-p))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-model-root-follows-the-completed-scan
   (let* ((outs (fq468-outputs envs initst))
          (sum (acl2::ssv-sum-squares words))
          (radicand (acl2::ssv-rms-radicand (cons (logext 8 exponent) words)))
          (root (acl2::ssv-isqrt radicand))
          (done (+ 52 k)))
     (implies (and (acl2::rp-capturable-mantissas words) (equal (len words) 256)
                   (unsigned-byte-p 8 exponent) (signed-byte-p 6 (logext 8 exponent))
                   (frst-prep k sum memory outs) (equal (frst-pin 'exponent-seen k outs) exponent)
                   (fqrj-service k envs outs) (fqrf-idle k outs))
              (and (equal (fqrf-p 'arg-seen (+ 2 k) outs) radicand)
                   (equal (fqrf-p 'next-root done outs) root)
                   (posp root) (unsigned-byte-p 23 root)
                   (equal (fqrf-p 'phase-seen done outs) 7)
                   (equal (fqrf-p 'next-lane done outs) 0)
                   (equal (fqrf-p 'fault-seen done outs) 0))))
   :hints (("Goal"
            :use ((:instance fq468-final-rms-root-observes-the-square-accumulation
                             (outs (fq468-outputs envs initst)))
                  (:instance fqrj-real-request-returns-and-stores-the-scalar-integer-root
                             (s (acl2::ssv-sum-squares words)) (ex exponent))
                  fq468-final-rms-square-sum-selects-the-model-radicand
                  (:instance qrm-positive-radicand-has-a-positive-23-bit-root
                             (n (acl2::ssv-rms-radicand (cons (logext 8 exponent) words)))))
            :in-theory (e/d (frst-prep signed-byte-p integer-range-p)
                            (fq468-outputs fqrf-p fqrf-idle fqrj-service fqrf-bitrad fqrf-answer frst-pin
                             fqrj-records fqrj-expected acl2::rp-capturable-mantissas acl2::ssv-sum-squares
                             acl2::ssv-rms-radicand acl2::rp-epsilon-by-exponent acl2::rp-mean-bits
                             acl2::ssv-isqrt logext unsigned-byte-p))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-final-rms-layer-five-frame-determines-the-physical-root
  (let* ((outs (fq468-outputs envs initst))
         (edge (fq468-final-rms-input-edge-fsm-output-map))
         (exponent (fq468-projection-tile-pin 'exp-seen edge k outs))
         (capture (+ 2 k))
         (scan (+ 1024 capture))
         (prep (+ 1024 scan))
         (done (+ 52 prep))
         (radicand (acl2::ssv-rms-radicand (cons (logext 8 exponent) words)))
         (root (acl2::ssv-isqrt radicand)))
    (implies (and (fq468-g50-final-rms-input-live k envs outs)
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
                  (fqrf-idle prep outs))
             (and (equal (fqrf-p 'arg-seen (+ 2 prep) outs) radicand)
                  (equal (fqrf-p 'next-root done outs) root)
                  (posp root) (unsigned-byte-p 23 root)
                  (equal (fqrf-p 'phase-seen done outs) 7)
                  (equal (fqrf-p 'next-lane done outs) 0)
                  (equal (fqrf-p 'fault-seen done outs) 0))))
  :hints (("Goal"
           :use (fq468-g50-final-rms-start-opens-capture-with-the-layer-five-exponent
                 (:instance fq468-g50-final-rms-input-window-retains-the-start-exponent
                            (n 256) (row 0) (k (+ 2 k)) (frame words)
                            (exponent (fq468-projection-tile-pin 'exp-seen
                                       (fq468-final-rms-input-edge-fsm-output-map) k (fq468-outputs envs initst))))
                 (:instance fq468-g50-final-rms-layer-five-load-and-scan-produce-the-model-square-sum
                            (k (+ 2 k)) (frame words)
                            (exponent (fq468-projection-tile-pin 'exp-seen
                                       (fq468-final-rms-input-edge-fsm-output-map) k (fq468-outputs envs initst))))
                 (:instance fq468-final-rms-model-root-follows-the-completed-scan
                            (k (+ 2050 k)) (memory (fq468-final-rms-pack-vector-prefix 256 words))
                            (exponent (fq468-projection-tile-pin 'exp-seen
                                       (fq468-final-rms-input-edge-fsm-output-map) k (fq468-outputs envs initst)))))
           :in-theory (e/d (fq468-g50-final-rms-input-live)
                           (fsm-eval g50-candidate-board-fsm fq468-outputs fq468-projection-tile-pin
                            fqrf-p fqrf-idle fqrj-service frst-pin frst-prep frsqs-window
                            fq468-g50-layer-five-resident-frame fq468-g50-final-rms-input-window
                            fq468-g50-final-rms-input-position fq468-g50-final-rms-scale-window
                            acl2::rp-capturable-mantissas acl2::ssv-sum-squares acl2::ssv-rms-radicand
                            acl2::ssv-isqrt signed-byte-p frsqs-records frsqs-expected
                            fq468-final-rms-pack-vector-prefix
                            logext unsigned-byte-p lhs-eval-zx nth nthcdr take
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:e fq468-final-rms-input-edge-fsm-output-map)))
           :do-not-induct t))
  :rule-classes nil)
