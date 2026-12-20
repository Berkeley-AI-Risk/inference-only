(in-package "SV")

(include-book "kv-ddr-app-write-offer" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-ddr-request-fifo-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-ddr-model-write-admission" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthm fq468-kv-ddr-reference-lanes-fit-their-packed-width
  (unsigned-byte-p (* 16 (nfix count))
                   (fq468-kv-write-reference-lanes count lane address values))
  :hints (("Goal"
           :induct (fq468-kv-write-reference-lanes count lane address values)
           :in-theory (e/d (bitops::unsigned-byte-p-of-logapp)
                           (unsigned-byte-p logapp loghead logtail nth))
           :do-not '(generalize eliminate-destructors)))))

(local (defthm fq468-kv-ddr-reference-data-has-the-write-width-and-exponent-padding
  (let ((data (fq468-kv-write-reference-data head word keys values key-exponents value-exponents)))
    (and (unsigned-byte-p 256 data)
         (implies (equal word 8) (unsigned-byte-p 16 data))))
  :hints (("Goal"
           :use ((:instance fq468-kv-ddr-reference-lanes-fit-their-packed-width
                   (count 16) (lane 0) (address (fq468-kv-write-data-address head word)) (values keys))
                 (:instance fq468-kv-ddr-reference-lanes-fit-their-packed-width
                   (count 16) (lane 0) (address (fq468-kv-write-data-address head word))))
           :in-theory (e/d (fq468-kv-write-reference-data bitops::unsigned-byte-p-of-logapp)
                           (fq468-kv-ddr-reference-lanes-fit-their-packed-width
                            fq468-kv-write-reference-lanes unsigned-byte-p logapp loghead logtail))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-kv-modeled-write-descriptor-meets-the-app-address-and-padding-policy
  (let* ((layer (fq468-kv-write-shadow-pin 'layer-seen capture outs))
         (position (fq468-kv-write-shadow-pin 'position-seen capture outs))
         (head (fq468-kv-write-native-pin 'head-seen capture outs))
         (word (fq468-kv-write-native-pin 'word-seen capture outs))
         (epoch (fq468-kv-ddr-write-admission-pin 'epoch-seen issue outs))
         (data (fq468-kv-write-reference-data
                head word (fourth key-source) (fourth value-source)
                (fq468-kv-write-model-exponents key-source)
                (fq468-kv-write-model-exponents value-source))))
    (implies (and (fq468-kv-write-native-typed-clock capture envs outs)
                  (fq468-kv-ddr-write-admission-clock issue envs outs))
             (fq468-kv-ddr-app-addressed-write-fields epoch layer position head word data)))
  :hints (("Goal"
           :use ((:instance fq468-kv-ddr-reference-data-has-the-write-width-and-exponent-padding
                   (head (fq468-kv-write-native-pin 'head-seen capture outs))
                   (word (fq468-kv-write-native-pin 'word-seen capture outs))
                   (keys (fourth key-source)) (values (fourth value-source))
                   (key-exponents (fq468-kv-write-model-exponents key-source))
                   (value-exponents (fq468-kv-write-model-exponents value-source))))
           :in-theory
           (e/d (fq468-kv-write-native-typed-clock fq468-kv-ddr-write-admission-clock fq468-kv-ddr-app-addressed-write-fields)
                (fq468-kv-write-native-pin fq468-kv-write-shadow-pin fq468-kv-ddr-write-admission-pin
                 fq468-kv-write-reference-data fq468-kv-write-model-exponents fq468-kv-guard-boundary-pin
                 lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar take nthcdr unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-kv-ddr-modeled-head-admission-index-is-natural
  (implies (fq468-kv-ddr-write-admission-clock k envs outs)
           (natp k))
  :hints (("Goal" :in-theory (enable fq468-kv-ddr-write-admission-clock)))
  :rule-classes nil))

(local (defthm fq468-kv-ddr-modeled-head-source-sees-the-admission-pins
  (and (equal (fq468-kv-ddr-request-source-pin 'packet-seen k outs)
              (fq468-kv-ddr-write-admission-pin 'fifo-data k outs))
       (equal (fq468-kv-ddr-request-source-pin 'valid-seen k outs)
              (fq468-kv-ddr-write-admission-pin 'fifo-valid k outs))
       (equal (fq468-kv-ddr-request-source-pin 'ready-seen k outs)
              (fq468-kv-ddr-write-admission-pin 'fifo-ready-seen k outs)))
  :hints (("Goal"
           :in-theory
           (e/d (fq468-kv-ddr-request-source-pin fq468-kv-ddr-write-admission-pin
                 fq468-projection-tile-pin fq468-kv-ddr-request-fifo-source-ports-fsm-output-map
                 fq468-kv-ddr-write-admission-ports-fsm-output-map)
                (lhs-eval-zx lhs-eval-zx-of-cons nth))
           :do-not-induct t))))

(defthm fq468-g50-kv-ddr-request-fifo-head-contains-the-modeled-write-packet
  (let* ((outs (fq468-outputs envs initst))
         (capture (+ start (* 2 n) (* 2 gap)))
         (first-owned (+ 2 capture))
         (issue (+ first-owned (* 2 stalls)))
         (pointer (fq468-kv-ddr-request-source-pin 'pointer-seen issue outs))
         (prefetch (+ 2 issue (* 2 transport)))
         (offered (+ 2 prefetch))
         (layer (fq468-kv-write-shadow-pin 'layer-seen capture outs))
         (position (fq468-kv-write-shadow-pin 'position-seen capture outs))
         (head (fq468-kv-write-native-pin 'head-seen capture outs))
         (word (fq468-kv-write-native-pin 'word-seen capture outs))
         (epoch (fq468-kv-ddr-write-admission-pin 'epoch-seen issue outs))
         (reference (fq468-kv-write-reference-data
                     head word (fourth key-source) (fourth value-source)
                     (fq468-kv-write-model-exponents key-source)
                     (fq468-kv-write-model-exponents value-source))))
    (implies (and (natp stalls) (natp capture) (natp transport)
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
                  (fq468-kv-ddr-request-prefetch-clock prefetch envs outs))
             (and (equal (fq468-kv-ddr-request-destination-pin 'valid-seen offered outs) 1)
                  (equal (fq468-kv-ddr-request-destination-pin 'data-seen offered outs)
                         (fq468-kv-ddr-addressed-write-packet epoch layer position head word reference)))))
  :hints (("Goal"
           :use (fq468-g50-kv-ddr-source-queue-admits-the-modeled-write-record
                 (:instance fq468-kv-ddr-modeled-head-admission-index-is-natural
                   (k (+ 2 start (* 2 n) (* 2 gap) (* 2 stalls))) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-kv-guard-requests-its-saved-word-and-typed-address
                   (k (+ 2 start (* 2 n) (* 2 gap) (* 2 stalls))))
                 (:instance fq468-g50-kv-ddr-acceptance-at-the-guard-enqueues-the-boundary-packet
                   (k (+ 2 start (* 2 n) (* 2 gap) (* 2 stalls))))
                 (:instance fq468-g50-kv-request-fifo-captures-the-packet-at-the-original-source-clock
                   (k (+ 2 start (* 2 n) (* 2 gap) (* 2 stalls))) (stalls transport)))
           :in-theory
           (e/d (fq468-kv-ddr-addressed-write-packet fq468-kv-ddr-request-source-hit
                 fq468-kv-ddr-request-push-to-slot)
                (fq468-outputs fq468-kv-write-model-offer-clock fq468-kv-write-root-clock
                    fq468-kv-write-native-typed-clock fq468-kv-write-root-pin fq468-kv-write-guard-pin
                    fq468-kv-guard-write-captured-clock fq468-kv-guard-owned-write-window
                    fq468-kv-guard-boundary-write-clock fq468-kv-ddr-write-admission-clock
                    fq468-kv-guard-boundary-pin fq468-kv-ddr-write-admission-pin
                    fq468-kv-write-native-pin fq468-kv-write-shadow-pin fq468-kv-ddr-write-packet
                    fq468-kv-write-reference-data fq468-kv-write-model-exponents fq468-kv-write-shadow-address
                    fq468-kv-guard-boundary-write fq468-kv-guard-captured-write fq468-kv-ddr-packet-for-record
                    fq468-kv-ddr-request-source-clock fq468-kv-ddr-request-source-pin
                    fq468-kv-ddr-request-destination-pin fq468-kv-ddr-request-core-edge
                    fq468-kv-ddr-request-slot-hold-window fq468-kv-ddr-request-read-hold-window
                    fq468-kv-ddr-request-prefetch-clock loghead))
           :do-not-induct t))
  :rule-classes nil)
