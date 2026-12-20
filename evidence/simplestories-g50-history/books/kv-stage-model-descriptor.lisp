(in-package "SV")

(include-book "kv-stage-model-source-controls" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund fq468-kv-model-descriptor-source-controls (source stage gap k envs outs)
  (let ((accept (fq468-projection-write-accept-clock 127 (first source) (second source))))
    (and (natp gap) (equal k (+ 2 accept (* 2 gap)))
         (if (equal stage 5)
             (and (fq468-rotary-exponent-write-clock 5 127 accept envs outs)
                  (fq468-rotary-native-exponent-hold-window gap 2 (+ 2 accept) envs outs))
           (and (fq468-rotary-native-final-projection-exponent-clock 3 accept envs outs)
                (fq468-value-exponent-hold-window gap (+ 2 accept) envs outs))))))

(local (defthm fq468-kv-model-writeback-qualifies-a-retained-exponent
  (implies (and (fq468-kv-model-source-writeback stage source envs outs)
                (fq468-kv-model-descriptor-source-controls source stage gap k envs outs))
           (fq468-kv-native-descriptor-source source stage gap k envs outs))
  :hints (("Goal"
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(fq468-kv-model-source-writeback fq468-kv-model-descriptor-source-controls
                                        fq468-kv-native-descriptor-source))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-kv-model-source-exponents-reach-the-accepted-cache-descriptor
  (let* ((outs (fq468-outputs envs initst))
         (key-code (loghead 8 (third key-source)))
         (value-code (loghead 8 (third value-source))))
    (implies (and (fq468-kv-native-descriptor-accept-clock k envs outs)
                  (fq468-kv-model-source-writeback 5 key-source envs outs)
                  (fq468-kv-model-source-writeback 3 value-source envs outs)
                  (fq468-kv-model-descriptor-source-controls key-source 5 key-gap k envs outs)
                  (fq468-kv-model-descriptor-source-controls value-source 3 value-gap k envs outs))
             (and (equal (fq468-kv-native-stage-pin 'begin-valid k outs) 1)
                  (equal (fq468-kv-native-stage-pin 'br-seen k outs) 1)
                  (equal (fq468-kv-native-stage-pin 'started-seen (+ 2 k) outs) 1)
                  (equal (fq468-kv-native-stage-pin 'stage-layer k outs) (fq468-kv-native-stage-pin 'layer-seen k outs))
                  (equal (fq468-kv-native-stage-pin 'stage-position k outs) (fq468-kv-native-stage-pin 'pos-seen k outs))
                  (equal (fq468-kv-native-stage-pin 'stage-key-exp k outs) (logapp 8 key-code key-code))
                  (equal (fq468-kv-native-stage-pin 'stage-value-exp k outs) (logapp 8 value-code value-code)))))
  :hints (("Goal"
           :use ((:instance fq468-kv-model-writeback-qualifies-a-retained-exponent
                   (stage 5) (source key-source) (gap key-gap) (outs (fq468-outputs envs initst)))
                 (:instance fq468-kv-model-writeback-qualifies-a-retained-exponent
                   (stage 3) (source value-source) (gap value-gap) (outs (fq468-outputs envs initst)))
                 fq468-g50-kv-native-descriptor-accepts-the-live-layer-position-and-exponents
                 fq468-g50-kv-native-descriptor-carries-the-two-retained-frame-exponents)
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
