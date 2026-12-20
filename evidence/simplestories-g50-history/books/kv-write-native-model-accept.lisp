(in-package "SV")

(include-book "kv-write-native-model-offer" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-write-root-contacts" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-kv-write-guard-takes-request (k outs)
  (and (equal (fq468-kv-write-guard-pin 'write-valid k outs) 1)
       (equal (fq468-kv-write-guard-pin 'write-ready k outs) 1)))

(defthm fq468-g50-kv-integrity-guard-accepts-the-modeled-write-word
  (let* ((outs (fq468-outputs envs initst))
         (sample (+ start (* 2 n) (* 2 gap)))
         (head (fq468-kv-write-native-pin 'head-seen sample outs))
         (word (fq468-kv-write-native-pin 'word-seen sample outs)))
    (implies (and (fq468-kv-write-model-offer-clock n start gap key-source value-source envs outs)
                  (fq468-kv-write-root-clock sample envs outs)
                  (equal (fq468-kv-write-root-pin 'terminal-seen sample outs) 0)
                  (equal (fq468-kv-write-guard-pin 'write-ready sample outs) 1))
             (and (fq468-kv-write-guard-takes-request sample outs)
                  (equal (fq468-kv-write-root-pin 'child-ready sample outs) 1)
                  (equal (fq468-kv-write-guard-pin 'write-data sample outs)
                         (fq468-kv-write-reference-data
                          head word (fourth key-source) (fourth value-source)
                          (fq468-kv-write-model-exponents key-source)
                          (fq468-kv-write-model-exponents value-source))))))
  :hints (("Goal"
           :use (fq468-g50-kv-model-offer-clock-presents-the-reference-write-word
                 (:instance fq468-g50-kv-write-root-routes-the-serializer-into-the-integrity-guard
                   (k (+ start (* 2 n) (* 2 gap)))))
           :in-theory
           (e/d (fq468-kv-write-guard-takes-request)
                (fq468-outputs fq468-kv-write-model-offer-clock fq468-kv-write-root-clock
                 fq468-kv-write-native-pin fq468-kv-write-root-pin fq468-kv-write-guard-pin
                 fq468-kv-write-reference-data fq468-kv-write-model-exponents))
           :do-not-induct t))
  :rule-classes nil)
