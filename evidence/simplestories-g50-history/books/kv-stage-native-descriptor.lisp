(in-package "SV")

(include-book "kv-stage-native-contacts" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "rotary-normalizer-result-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-value-normalizer-exponent" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthm fq468-kv-native-descriptor-fields-follow-the-layer-and-exponent-wires
  (and (equal (fq468-kv-native-stage-pin 'stage-layer k outs) (fq468-kv-native-stage-pin 'layer-seen k outs))
       (equal (fq468-kv-native-stage-pin 'stage-key-exp k outs)
              (4vec-concat 8 (fq468-kv-native-stage-pin 'ke-seen k outs) (fq468-kv-native-stage-pin 'ke-seen k outs)))
       (equal (fq468-kv-native-stage-pin 'stage-value-exp k outs)
              (4vec-concat 8 (fq468-kv-native-stage-pin 've-seen k outs) (fq468-kv-native-stage-pin 've-seen k outs))))
  :hints (("Goal"
           :in-theory (e/d (fq468-kv-native-stage-pin fq468-projection-tile-pin
                            fq468-kv-stage-paired-ports-fsm-output-map lhs-eval-zx-of-cons lhs-eval-zx-of-nil
                            4vec-concat bitops::loghead-of-loghead-split)
                           (lhs-eval-zx nth loghead))))
  :rule-classes nil))

(local (defthm fq468-kv-native-descriptor-repeats-each-defined-exponent-byte
  (implies (unsigned-byte-p 8 code)
           (equal (4vec-concat 8 code code) (logapp 8 code code)))
  :hints (("Goal"
           :in-theory (e/d (4vec-concat 4vec->upper 4vec->lower 4vec-p-when-integerp)
                           (logapp))))
  :rule-classes nil))

(defund fq468-kv-native-descriptor-accept-clock (k envs outs)
  (and (fq468-kv-native-released-clock k envs outs)
       (equal (fq468-kv-native-stage-pin 'started-seen k outs) 0)
       (equal (fq468-kv-native-stage-pin 'br-seen k outs) 1)
       (unsigned-byte-p 11 (fq468-kv-native-stage-pin 'pos-seen k outs))
       (unsigned-byte-p 8 (fq468-kv-native-stage-pin 'ke-seen k outs))
       (unsigned-byte-p 8 (fq468-kv-native-stage-pin 've-seen k outs))))

(defthm fq468-g50-kv-native-descriptor-accepts-the-live-layer-position-and-exponents
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-kv-native-descriptor-accept-clock k envs outs)
             (and (equal (fq468-kv-native-stage-pin 'begin-valid k outs) 1)
                  (equal (fq468-kv-native-stage-pin 'br-seen k outs) 1)
                  (equal (fq468-kv-native-stage-pin 'started-seen (+ 2 k) outs) 1)
                  (equal (fq468-kv-native-stage-pin 'stage-layer k outs) (fq468-kv-native-stage-pin 'layer-seen k outs))
                  (equal (fq468-kv-native-stage-pin 'stage-position k outs) (fq468-kv-native-stage-pin 'pos-seen k outs))
                  (equal (fq468-kv-native-stage-pin 'stage-key-exp k outs)
                         (logapp 8 (fq468-kv-native-stage-pin 'ke-seen k outs) (fq468-kv-native-stage-pin 'ke-seen k outs)))
                  (equal (fq468-kv-native-stage-pin 'stage-value-exp k outs)
                         (logapp 8 (fq468-kv-native-stage-pin 've-seen k outs) (fq468-kv-native-stage-pin 've-seen k outs))))))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-stage-routes-one-descriptor-and-one-pending-pair
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-g50-kv-stage-position-port-zero-extends-the-live-position (base-cycle k))
                 (:instance fq468-kv-native-descriptor-fields-follow-the-layer-and-exponent-wires
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-kv-native-descriptor-repeats-each-defined-exponent-byte
                   (code (fq468-kv-native-stage-pin 'ke-seen k (fq468-outputs envs initst))))
                 (:instance fq468-kv-native-descriptor-repeats-each-defined-exponent-byte
                   (code (fq468-kv-native-stage-pin 've-seen k (fq468-outputs envs initst)))))
           :in-theory (e/d (fq468-kv-native-descriptor-accept-clock fq468-kv-native-released-clock
                            fq468-kv-native-stage-pin fq468-projection-tile-pin fq468-kv-stage-paired-ports-fsm-output-map
                            fq468-outputs fq468-clock unsigned-byte-p integer-range-p)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take logapp
                            4vec-concat 4vec-equal lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

; On either side the cache descriptor observes the retained exponent at
; its own acceptance clock, after that projection's final accepted write.
(defund fq468-kv-native-descriptor-source (source stage gap k envs outs)
  (let* ((stalls (first source)) (write (second source))
         (accept (fq468-projection-write-accept-clock 127 stalls write)))
    (and (natp write) (equal (len stalls) 128) (natp gap)
         (equal k (+ 2 accept (* 2 gap)))
         (fq468-projection-modeled-write-frame-transfers stalls 0 write 128 (third source) (fourth source) outs)
         (if (equal stage 5)
             (and (fq468-rotary-scratch-sampled-accepts stalls 5 0 write envs outs)
                  (fq468-rotary-exponent-write-clock 5 127 accept envs outs)
                  (fq468-rotary-native-exponent-hold-window gap 2 (+ 2 accept) envs outs))
           (and (fq468-projection-qkv-sampled-accepts stalls 3 0 write envs outs)
                (fq468-rotary-native-final-projection-exponent-clock 3 accept envs outs)
                (fq468-value-exponent-hold-window gap (+ 2 accept) envs outs))))))

(defthm fq468-g50-kv-native-descriptor-carries-the-two-retained-frame-exponents
  (let* ((outs (fq468-outputs envs initst))
         (key-code (loghead 8 (third key-source)))
         (value-code (loghead 8 (third value-source))))
    (implies (and (fq468-kv-native-descriptor-accept-clock k envs outs)
                  (fq468-kv-native-descriptor-source key-source 5 key-gap k envs outs)
                  (fq468-kv-native-descriptor-source value-source 3 value-gap k envs outs))
             (and (equal (fq468-kv-native-stage-pin 'begin-valid k outs) 1)
                  (equal (fq468-kv-native-stage-pin 'br-seen k outs) 1)
                  (equal (fq468-kv-native-stage-pin 'stage-key-exp k outs) (logapp 8 key-code key-code))
                  (equal (fq468-kv-native-stage-pin 'stage-value-exp k outs) (logapp 8 value-code value-code)))))
  :hints (("Goal"
           :use (fq468-g50-kv-native-descriptor-accepts-the-live-layer-position-and-exponents
                 (:instance fq468-g50-rotary-final-transfer-supplies-the-retained-scratch-exponent
                   (stage 5) (stalls (first key-source)) (write (second key-source))
                   (exponent (third key-source)) (mantissas (fourth key-source)) (gap key-gap))
                 (:instance fq468-g50-value-frame-final-transfer-supplies-its-retained-exponent
                   (stalls (first value-source)) (write (second value-source))
                   (exponent (third value-source)) (mantissas (fourth value-source)) (gap value-gap)))
           :in-theory (e/d (fq468-kv-native-descriptor-source fq468-kv-native-stage-pin fq468-projection-tile-pin
                            fq468-projection-scratch-state-pin fq468-projection-scratch-state-fsm-output-map
                            fq468-rotary-native-selected-exponent fq468-rotary-native-operand-pin
                            fq468-rotary-scratch-operands-fsm-output-map fq468-kv-stage-paired-ports-fsm-output-map
                            fq468-frame-buffer-pin)
                           (fq468-outputs fq468-projection-write-accept-clock fq468-kv-native-descriptor-accept-clock
                            fq468-projection-modeled-write-frame-transfers fq468-rotary-scratch-sampled-accepts
                            fq468-projection-qkv-sampled-accepts fq468-rotary-exponent-write-clock
                            fq468-rotary-native-final-projection-exponent-clock fq468-rotary-native-exponent-hold-window
                            fq468-value-exponent-hold-window lhs-eval-zx lhs-eval-zx-of-cons nth loghead logapp))
           :do-not-induct t))
  :rule-classes nil)
