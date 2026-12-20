(in-package "SV")

(include-book "kv-ddr-request-fifo-modeled-head" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-ddr-app-write-transfer" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm fq468-kv-ddr-app-fifo-capture-clock-has-a-natural-sample-index
  (implies (fq468-kv-ddr-app-fifo-capture-clock k envs outs)
           (natp k))
  :hints (("Goal" :in-theory (enable fq468-kv-ddr-app-fifo-capture-clock fq468-clock)))
  :rule-classes nil))

(defthm fq468-g50-kv-modeled-write-reaches-the-actual-app-ddr-endpoint
  (let* ((outs (fq468-outputs envs initst))
         (capture (+ start (* 2 n) (* 2 gap)))
         (first-owned (+ 2 capture))
         (issue (+ first-owned (* 2 stalls)))
         (pointer (fq468-kv-ddr-request-source-pin 'pointer-seen issue outs))
         (prefetch (+ 2 issue (* 2 transport)))
         (offered (+ 2 prefetch))
         (saved (+ 2 offered))
         (accept (+ saved (* 2 endpoint-stalls)))
         (layer (fq468-kv-write-shadow-pin 'layer-seen capture outs))
         (position (fq468-kv-write-shadow-pin 'position-seen capture outs))
         (head (fq468-kv-write-native-pin 'head-seen capture outs))
         (word (fq468-kv-write-native-pin 'word-seen capture outs))
         (epoch (fq468-kv-ddr-write-admission-pin 'epoch-seen issue outs))
         (reference (fq468-kv-write-reference-data
                     head word (fourth key-source) (fourth value-source)
                     (fq468-kv-write-model-exponents key-source)
                     (fq468-kv-write-model-exponents value-source))))
    (implies (and (natp stalls) (natp capture) (natp transport) (natp endpoint-stalls)
                  (fq468-kv-write-model-offer-clock n start gap key-source value-source envs outs)
                  (fq468-kv-write-root-clock capture envs outs)
                  (fq468-kv-write-native-typed-clock capture envs outs)
                  (equal (fq468-kv-write-root-pin 'terminal-seen capture outs) 0)
                  (equal (fq468-kv-write-guard-pin 'write-ready capture outs) 1)
                  (fq468-kv-guard-write-captured-clock capture envs outs)
                  (fq468-kv-guard-owned-write-window stalls first-owned envs outs)
                  (fq468-kv-guard-boundary-write-clock issue envs outs)
                  (fq468-kv-ddr-write-admission-clock issue envs outs)
                  (equal (fq468-kv-guard-boundary-pin 'request-ready issue outs) 1)
                  (fq468-kv-ddr-request-source-clock issue envs outs)
                  (equal (fq468-kv-ddr-request-core-edge issue envs) 1)
                  (equal (fq468-kv-ddr-request-destination-pin 'pointer-seen issue outs) pointer)
                  (fq468-kv-ddr-request-slot-hold-window transport (loghead 2 pointer) (+ 2 issue) envs outs)
                  (fq468-kv-ddr-request-read-hold-window (+ 1 transport) issue envs outs)
                  (fq468-kv-ddr-request-prefetch-clock prefetch envs outs)
                  (fq468-kv-ddr-app-fifo-capture-clock offered envs outs)
                  (fq468-kv-ddr-app-write-wait-window endpoint-stalls saved envs outs)
                  (fq468-kv-ddr-app-endpoint-ready-clock accept envs outs)
                  (fq468-kv-ddr-request-destination-clock accept envs outs)
                  (equal (fq468-kv-ddr-request-app-edge accept envs) 1))
             (and (fq468-kv-ddr-app-endpoint-write-clock accept envs outs)
                  (equal (fq468-kv-ddr-app-endpoint-write-pin 'epoch-seen accept outs) epoch)
                  (equal (fq468-kv-ddr-request-destination-pin 'pop accept outs) 1)
                  (equal (fq468-kv-ddr-app-endpoint-write-pin 'endpoint-take accept outs) 1)
                  (equal (fq468-kv-ddr-app-endpoint-write-pin 'endpoint-write accept outs) 1)
                  (equal (fq468-kv-ddr-app-endpoint-write-pin 'endpoint-address accept outs)
                         (fq468-kv-write-shadow-address layer position head word))
                  (equal (fq468-kv-ddr-app-endpoint-write-pin 'endpoint-data accept outs) reference))))
  :hints (("Goal"
           :use (fq468-g50-kv-ddr-request-fifo-head-contains-the-modeled-write-packet
                 (:instance fq468-kv-ddr-app-fifo-capture-clock-has-a-natural-sample-index
                   (k (+ 6 start (* 2 n) (* 2 gap) (* 2 stalls) (* 2 transport))) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-kv-modeled-write-descriptor-meets-the-app-address-and-padding-policy
                   (capture (+ start (* 2 n) (* 2 gap))) (issue (+ 2 start (* 2 n) (* 2 gap) (* 2 stalls)))
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-kv-app-accepts-the-address-and-data-from-the-dequeued-fifo-head
                   (k (+ 6 start (* 2 n) (* 2 gap) (* 2 stalls) (* 2 transport)))
                   (stalls endpoint-stalls)
                   (layer (fq468-kv-write-shadow-pin 'layer-seen (+ start (* 2 n) (* 2 gap)) (fq468-outputs envs initst)))
                   (position (fq468-kv-write-shadow-pin 'position-seen (+ start (* 2 n) (* 2 gap)) (fq468-outputs envs initst)))
                   (head (fq468-kv-write-native-pin 'head-seen (+ start (* 2 n) (* 2 gap)) (fq468-outputs envs initst)))
                   (word (fq468-kv-write-native-pin 'word-seen (+ start (* 2 n) (* 2 gap)) (fq468-outputs envs initst)))
                   (epoch (fq468-kv-ddr-write-admission-pin 'epoch-seen
                            (+ 2 start (* 2 n) (* 2 gap) (* 2 stalls)) (fq468-outputs envs initst)))
                   (data (fq468-kv-write-reference-data
                          (fq468-kv-write-native-pin 'head-seen (+ start (* 2 n) (* 2 gap)) (fq468-outputs envs initst))
                          (fq468-kv-write-native-pin 'word-seen (+ start (* 2 n) (* 2 gap)) (fq468-outputs envs initst))
                          (fourth key-source) (fourth value-source)
                          (fq468-kv-write-model-exponents key-source)
                          (fq468-kv-write-model-exponents value-source)))))
           :in-theory
           (disable fq468-outputs fq468-kv-write-model-offer-clock fq468-kv-write-root-clock
                    fq468-kv-write-native-typed-clock fq468-kv-write-root-pin fq468-kv-write-guard-pin
                    fq468-kv-guard-write-captured-clock fq468-kv-guard-owned-write-window
                    fq468-kv-guard-boundary-write-clock fq468-kv-ddr-write-admission-clock
                    fq468-kv-guard-boundary-pin fq468-kv-ddr-write-admission-pin
                    fq468-kv-write-native-pin fq468-kv-write-shadow-pin fq468-kv-ddr-addressed-write-packet
                    fq468-kv-write-reference-data fq468-kv-write-model-exponents fq468-kv-write-shadow-address
                    fq468-kv-ddr-request-source-clock fq468-kv-ddr-request-source-pin
                    fq468-kv-ddr-request-destination-pin fq468-kv-ddr-request-core-edge
                    fq468-kv-ddr-request-slot-hold-window fq468-kv-ddr-request-read-hold-window
                    fq468-kv-ddr-request-prefetch-clock fq468-kv-ddr-app-addressed-write-fields
                    fq468-kv-ddr-app-fifo-capture-clock fq468-kv-ddr-app-write-wait-window
                    fq468-kv-ddr-app-endpoint-ready-clock fq468-kv-ddr-request-destination-clock
                    fq468-kv-ddr-request-app-edge fq468-kv-ddr-app-endpoint-write-clock
                    fq468-kv-ddr-app-endpoint-write-pin loghead)
           :do-not-induct t))
  :rule-classes nil)
