(in-package "SV")

(include-book "terminal-final-rms-divider-gain" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-final-rms-root" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-g50-final-rms-modeled-lane-clocks (prep age lane image envs outs)
  (let* ((stored (+ 52 prep))
         (read (fq468-final-rms-lane-read-phase prep age))
         (request (+ 2 read)))
    (and (natp prep) (natp age) (unsigned-byte-p 8 lane)
         (fq468-final-divider-hold-window nil (+ 26 age) prep envs outs)
         (fq468-final-divider-hold-window t (+ 1 age) stored envs outs)
         (fq468-final-divider-lane-read read lane envs outs)
         (fq468-g50-final-rms-gamma-request read lane image envs outs)
         (fq468-g50-final-rms-selector-clock read envs outs)
         (fqdf-health request envs outs)
         (equal (fqdf-p 'busy-seen request outs) 0)
         (equal (fqdf-p 'rv-seen request outs) 0)
         (fq468-g50-final-rms-divider-offer-window read envs outs))))

(defund fq468-g50-final-rms-modeled-vector-and-root (prep frame outs)
  (let ((memory (fq468-final-rms-pack-vector-prefix 256 (cdr frame)))
        (root (acl2::ssv-isqrt (acl2::ssv-rms-radicand frame))))
    (and (equal (len (cdr frame)) 256)
         (acl2::rp-capturable-mantissas (cdr frame))
         (unsigned-byte-p 4096 memory)
         (equal (fqdf-p 'memory-seen prep outs) memory)
         (unsigned-byte-p 23 root) (posp root)
         (equal (fqdf-p 'den-seen (+ 52 prep) outs) root))))

(local
 (defthm fq468-final-rms-model-coordinate-is-legal-for-the-divider
   (implies (and (acl2::rp-capturable-mantissas words)
                 (natp lane) (< lane (len words)))
            (and (signed-byte-p 16 (nth lane words))
                 (not (equal (nth lane words) -32768))))
   :hints (("Goal"
            :induct (nth lane words)
            :in-theory (enable nth acl2::rp-capturable-mantissas acl2::ssv-i16-p
                               signed-byte-p integer-range-p)))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-signed-minimum-bit-pattern
   (implies (equal (loghead 16 x) 32768)
            (equal (logext 16 x) -32768))
   :hints (("Goal"
            :use ((:instance bitops::cancel-loghead-under-logext
                             (bitops::m 16) (bitops::n 16)))
            :in-theory (disable loghead logext bitops::cancel-loghead-under-logext)))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-divider-word-is-the-model-frame-coordinate
   (let ((word (fq468-final-rms-divider-word (fq468-final-rms-pack-vector-prefix 256 words) lane)))
     (implies (and (unsigned-byte-p 8 lane) (equal (len words) 256) (acl2::rp-capturable-mantissas words))
              (and (equal word (loghead 16 (nth lane words)))
                   (not (equal word 32768))
                   (signed-byte-p 16 (nth lane words)))))
   :hints (("Goal"
            :use ((:instance fq468-final-rms-packed-frame-is-read-in-row-order (frame words) (row lane))
                  fq468-final-rms-model-coordinate-is-legal-for-the-divider
                  (:instance fq468-final-rms-signed-minimum-bit-pattern (x (nth lane words)))
                  (:instance acl2::logext-identity (acl2::size 16) (acl2::i (nth lane words))))
            :in-theory (e/d (frsa-word fq468-final-rms-divider-word unsigned-byte-p integer-range-p)
                            (fq468-final-rms-pack-vector-prefix acl2::rp-capturable-mantissas
                             loghead ash logext nth signed-byte-p acl2::logext-identity))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-final-rms-lane-service-accepts-the-modeled-divider-operands
  (let* ((outs (fq468-outputs envs initst))
         (read (fq468-final-rms-lane-read-phase prep age))
         (root (acl2::ssv-isqrt (acl2::ssv-rms-radicand frame))))
    (implies (and (fq468-g50-final-rms-modeled-vector-and-root prep frame outs)
                  (fq468-g50-final-rms-modeled-lane-clocks prep age lane image envs outs))
             (fqdf-start (+ 2 read) lane (loghead 16 (nth lane (cdr frame))) root envs outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-final-the-retained-frame-and-root-supply-the-divider-operands
                            (mem (fq468-final-rms-pack-vector-prefix 256 (cdr frame)))
                            (den (acl2::ssv-isqrt (acl2::ssv-rms-radicand frame))))
                 (:instance fq468-g50-final-rms-gamma-read-qualifies-the-divider-request
                            (read (fq468-final-rms-lane-read-phase prep age)))
                 (:instance fq468-final-rms-divider-word-is-the-model-frame-coordinate (words (cdr frame))))
           :in-theory (e/d (fq468-g50-final-rms-modeled-vector-and-root fq468-g50-final-rms-modeled-lane-clocks)
                           (fq468-outputs fsm-eval g50-candidate-board-fsm fqdf-start fqdf-p fqdf-health
                            fqdf-gamma fq468-final-divider-hold-window fq468-final-divider-lane-read
                            fq468-final-rms-lane-read-phase fq468-final-rms-divider-word fq468-final-rms-pack-vector-prefix
                            fq468-g50-final-rms-gamma-request fq468-g50-final-rms-selector-clock
                            fq468-g50-final-rms-divider-offer-window
                            acl2::rp-capturable-mantissas acl2::ssv-rms-radicand acl2::ssv-isqrt
                            loghead nth unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-final-rms-model-lane-reaches-the-normalizer-ingress
  (let* ((outs (fq468-outputs envs initst))
         (read (fq468-final-rms-lane-read-phase prep age))
         (offer (+ 66 read)))
    (implies (and (fq468-g50-final-rms-modeled-vector-and-root prep frame outs)
                  (fq468-g50-final-rms-modeled-lane-clocks prep age lane image envs outs))
             (and (equal (fq468-final-rms-raw-input-pin 'input-valid offer outs) 1)
                  (equal (fq468-final-rms-raw-input-pin 'input-row offer outs) lane)
                  (equal (logext 50 (fq468-final-rms-raw-input-pin 'input-raw offer outs))
                         (nth lane (acl2::fq468-final-rms-raw-values frame image)))
                  (equal (logext 8 (fq468-final-rms-raw-input-pin 'input-exponent offer outs))
                         (acl2::fq468-final-rms-source-exponent image))
                  (equal (fq468-final-rms-raw-input-pin 'input-last offer outs)
                         (if (equal lane 255) 1 0)))))
  :hints (("Goal"
           :use (fq468-g50-final-rms-lane-service-accepts-the-modeled-divider-operands
                 (:instance fq468-g50-final-rms-divider-and-detached-gamma-produce-the-raw-lane
                            (read (fq468-final-rms-lane-read-phase prep age))
                            (word (loghead 16 (nth lane (cdr frame))))
                            (root (acl2::ssv-isqrt (acl2::ssv-rms-radicand frame))))
                 (:instance fq468-g50-final-rms-gamma-request-loads-the-model-fields
                            (k (fq468-final-rms-lane-read-phase prep age)))
                 (:instance fq468-final-rms-divider-word-is-the-model-frame-coordinate (words (cdr frame)))
                 fq468-final-rms-decoded-lane-product-is-the-detached-model-value)
           :in-theory (e/d (fq468-g50-final-rms-modeled-vector-and-root fq468-g50-final-rms-modeled-lane-clocks
                            unsigned-byte-p integer-range-p)
                           (fq468-outputs fsm-eval g50-candidate-board-fsm fqdf-start fqdf-p fqdf-health
                            fq468-final-divider-hold-window fq468-final-divider-lane-read fq468-final-rms-lane-read-phase
                            fq468-final-rms-divider-word fq468-final-rms-pack-vector-prefix fq468-final-rms-unit-word
                            fq468-g50-final-rms-gamma-request fq468-g50-final-rms-gamma-fields
                            fq468-g50-final-rms-selector-clock
                            fq468-g50-final-rms-divider-offer-window fq468-final-rms-raw-input-pin
                            acl2::rp-capturable-mantissas acl2::ssv-rms-radicand acl2::ssv-isqrt
                            acl2::fq468-final-rms-gamma acl2::fq468-final-rms-metadata
                            acl2::fq468-final-rms-raw-values acl2::fq468-final-rms-source-exponent
                            acl2::ssv-meta-multiplier acl2::ssv-bits loghead logext nth))
           :do-not-induct t))
  :rule-classes nil)
