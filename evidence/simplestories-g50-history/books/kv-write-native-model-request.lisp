(in-package "SV")

(include-book "kv-write-native-model-accept" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-write-native-typed-contacts" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-kv-write-guard-descriptor (k outs)
  (list (fq468-kv-write-guard-pin 'write-layer k outs)
        (fq468-kv-write-guard-pin 'write-position k outs)
        (fq468-kv-write-guard-pin 'write-head k outs)
        (fq468-kv-write-guard-pin 'write-word k outs)
        (fq468-kv-write-guard-pin 'write-shadow k outs)))

(defthm fq468-g50-kv-integrity-guard-accepts-the-modeled-typed-record
  (let* ((outs (fq468-outputs envs initst))
         (sample (+ start (* 2 n) (* 2 gap)))
         (head (fq468-kv-write-native-pin 'head-seen sample outs))
         (word (fq468-kv-write-native-pin 'word-seen sample outs))
         (layer (fq468-kv-write-shadow-pin 'layer-seen sample outs))
         (position (fq468-kv-write-shadow-pin 'position-seen sample outs)))
    (implies (and (fq468-kv-write-model-offer-clock n start gap key-source value-source envs outs)
                  (fq468-kv-write-root-clock sample envs outs)
                  (fq468-kv-write-native-typed-clock sample envs outs)
                  (equal (fq468-kv-write-root-pin 'terminal-seen sample outs) 0)
                  (equal (fq468-kv-write-guard-pin 'write-ready sample outs) 1))
             (and (fq468-kv-write-guard-takes-request sample outs)
                  (equal (fq468-kv-write-guard-descriptor sample outs)
                         (list layer position head word
                               (fq468-kv-write-shadow-address layer position head word)))
                  (equal (fq468-kv-write-guard-pin 'write-data sample outs)
                         (fq468-kv-write-reference-data
                          head word (fourth key-source) (fourth value-source)
                          (fq468-kv-write-model-exponents key-source)
                          (fq468-kv-write-model-exponents value-source))))))
  :hints (("Goal"
           :use (fq468-g50-kv-integrity-guard-accepts-the-modeled-write-word
                 (:instance fq468-g50-kv-write-typed-clock-derives-the-integrity-guard-descriptor
                   (k (+ start (* 2 n) (* 2 gap)))))
           :in-theory
           (e/d (fq468-kv-write-guard-descriptor)
                (fq468-outputs fq468-kv-write-model-offer-clock fq468-kv-write-root-clock
                 fq468-kv-write-native-typed-clock fq468-kv-write-native-pin fq468-kv-write-shadow-pin
                 fq468-kv-write-root-pin fq468-kv-write-guard-pin fq468-kv-write-guard-takes-request
                 fq468-kv-write-shadow-address fq468-kv-write-reference-data fq468-kv-write-model-exponents))
           :do-not-induct t))
  :rule-classes nil)
