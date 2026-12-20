(in-package "SV")

(include-book "kv-write-native-model-lanes" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-write-native-command" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-reference-word-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthm fq468-kv-write-model-exponents-are-a-defined-word
  (unsigned-byte-p 16 (fq468-kv-write-model-exponents source))
  :hints (("Goal"
           :in-theory (e/d (fq468-kv-write-model-exponents bitops::unsigned-byte-p-of-logapp
                            bitops::unsigned-byte-p-of-loghead)
                           (unsigned-byte-p logapp loghead))))))

(defund fq468-kv-write-model-offer-clock (n start gap key-source value-source envs outs)
  (let* ((sample (+ start (* 2 n) (* 2 gap)))
         (head (fq468-kv-write-native-pin 'head-seen sample outs))
         (word (fq468-kv-write-native-pin 'word-seen sample outs)))
    (and (fq468-kv-write-native-command-clock sample envs outs)
         (equal (fq468-kv-write-native-pin 'phase-seen sample outs) 2)
         (equal (fq468-kv-write-native-pin 'ke-seen sample outs) (fq468-kv-write-model-exponents key-source))
         (equal (fq468-kv-write-native-pin 've-seen sample outs) (fq468-kv-write-model-exponents value-source))
         (fq468-kv-write-stage-source-window n start gap key-source value-source envs outs)
         (fq468-kv-write-model-lane-window 16 0 (fq468-kv-write-data-address head word)
                                             n start gap envs outs))))

(defthm fq468-g50-kv-model-offer-clock-presents-the-reference-write-word
  (let* ((outs (fq468-outputs envs initst))
         (sample (+ start (* 2 n) (* 2 gap)))
         (head (fq468-kv-write-native-pin 'head-seen sample outs))
         (word (fq468-kv-write-native-pin 'word-seen sample outs)))
    (implies (fq468-kv-write-model-offer-clock n start gap key-source value-source envs outs)
             (and (equal (fq468-kv-write-native-pin 'write-valid sample outs) 1)
                  (equal (fq468-kv-write-native-pin 'write-data sample outs)
                         (fq468-kv-write-reference-data
                          head word (fourth key-source) (fourth value-source)
                          (fq468-kv-write-model-exponents key-source)
                          (fq468-kv-write-model-exponents value-source))))))
  :hints
  (("Goal"
    :use ((:instance fq468-g50-kv-write-sampled-command-selects-its-address-and-offer
             (k (+ start (* 2 n) (* 2 gap))))
          (:instance fq468-g50-kv-write-lane-window-exposes-the-retained-model-pairs
             (count 16) (lane 0)
             (address (logapp 2
                              (fq468-kv-write-native-pin 'word-seen (+ start (* 2 n) (* 2 gap)) (fq468-outputs envs initst))
                              (fq468-kv-write-native-pin 'head-seen (+ start (* 2 n) (* 2 gap)) (fq468-outputs envs initst)))))
          (:instance fq468-g50-kv-write-samples-its-physical-lane-list-in-order
             (count 16) (lane 0) (k (+ start (* 2 n) (* 2 gap))))
          (:instance fq468-kv-write-model-pair-words-are-defined-at-every-lane
             (count 16) (lane 0) (keys (fourth key-source)) (values (fourth value-source))
             (address (logapp 2
                              (fq468-kv-write-native-pin 'word-seen (+ start (* 2 n) (* 2 gap)) (fq468-outputs envs initst))
                              (fq468-kv-write-native-pin 'head-seen (+ start (* 2 n) (* 2 gap)) (fq468-outputs envs initst)))))
          (:instance fq468-kv-write-mux-clock-follows-from-the-command-and-defined-payload
             (k (+ start (* 2 n) (* 2 gap))) (outs (fq468-outputs envs initst)))
          (:instance fq468-g50-kv-write-offers-the-selected-physical-cells-or-exponents
             (k (+ start (* 2 n) (* 2 gap))))
          (:instance fq468-kv-write-packing-model-pairs-produces-the-reference-lanes
             (count 16) (lane 0) (keys (fourth key-source)) (values (fourth value-source))
             (address (logapp 2
                              (fq468-kv-write-native-pin 'word-seen (+ start (* 2 n) (* 2 gap)) (fq468-outputs envs initst))
                              (fq468-kv-write-native-pin 'head-seen (+ start (* 2 n) (* 2 gap)) (fq468-outputs envs initst))))
             (value-p (<= 4 (fq468-kv-write-native-pin 'word-seen (+ start (* 2 n) (* 2 gap))
                                                       (fq468-outputs envs initst))))))
    :in-theory
    (e/d (fq468-kv-write-model-offer-clock fq468-kv-write-native-command-clock
          fq468-kv-write-reference-data fq468-kv-write-data-address bitops::unsigned-byte-p-of-logapp)
         (fq468-outputs fq468-kv-write-native-pin fq468-kv-write-model-exponents
          fq468-kv-write-model-lane-window fq468-kv-write-stage-source-window
          fq468-kv-write-reference-lanes fq468-kv-write-model-pairs fq468-kv-write-pack-selected-pairs
          fq468-kv-write-native-mux-clock fq468-kv-write-native-lane-read-window
          fq468-kv-write-native-pairs fq468-kv-write-native-cells fq468-kv-write-defined-pairs
          lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
          unsigned-byte-p logapp loghead logtail))
    :do-not-induct t))
  :rule-classes nil)
