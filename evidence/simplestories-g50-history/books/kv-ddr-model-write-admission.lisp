(in-package "SV")

(include-book "kv-ddr-owned-write-admission" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-write-native-model-request" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm fq468-kv-ddr-address-mapper-sees-the-guard-owned-fields
  (let ((record (fq468-kv-guard-captured-write k outs)))
    (and (equal (fq468-kv-guard-boundary-pin 'layer-seen k outs) (first record))
         (equal (fq468-kv-guard-boundary-pin 'position-seen k outs) (second record))
         (equal (fq468-kv-guard-boundary-pin 'head-seen k outs) (third record))
         (equal (fq468-kv-guard-boundary-pin 'word-seen k outs) (fourth record))))
  :hints (("Goal"
           :in-theory
           (e/d (fq468-kv-guard-captured-write fq468-kv-guard-boundary-pin fq468-kv-guard-write-capture-pin
                 fq468-projection-tile-pin fq468-kv-guard-write-boundary-ports-fsm-output-map
                 fq468-kv-guard-write-capture-ports-fsm-output-map)
                (lhs-eval-zx lhs-eval-zx-of-cons nth))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-g50-kv-ddr-boundary-address-belongs-to-the-preserved-record
  (let* ((outs (fq468-outputs envs initst))
         (issue (+ k 2 (* 2 n)))
         (record (fq468-kv-guard-source-write k outs)))
    (implies (and (natp n) (natp k)
                  (fq468-kv-guard-write-captured-clock k envs outs)
                  (fq468-kv-guard-owned-write-window n (+ 2 k) envs outs)
                  (fq468-kv-guard-boundary-write-clock issue envs outs)
                  (equal (fq468-kv-guard-boundary-pin 'request-ready issue outs) 1))
             (equal (fq468-kv-guard-boundary-pin 'request-address issue outs)
                    (fq468-kv-write-shadow-address
                     (first record) (second record) (third record) (fourth record)))))
  :hints (("Goal"
           :use (fq468-g50-kv-guard-boundary-accepts-the-record-from-its-source-handshake
                 (:instance fq468-g50-kv-guard-requests-its-saved-word-and-typed-address
                   (k (+ k 2 (* 2 n))))
                 (:instance fq468-kv-ddr-address-mapper-sees-the-guard-owned-fields
                   (k (+ k 2 (* 2 n))) (outs (fq468-outputs envs initst))))
           :in-theory
           (e/d (fq468-kv-guard-captured-write)
                (fq468-outputs fq468-kv-guard-owned-write-window fq468-kv-guard-write-captured-clock
                 fq468-kv-guard-boundary-write-clock fq468-kv-guard-boundary-pin
                 fq468-kv-guard-source-write fq468-kv-guard-boundary-write fq468-kv-write-shadow-address
                 fq468-kv-guard-write-capture-pin))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-kv-ddr-source-queue-admits-the-modeled-write-record
  (let* ((outs (fq468-outputs envs initst))
         (capture (+ start (* 2 n) (* 2 gap)))
         (first-owned (+ 2 capture))
         (issue (+ first-owned (* 2 stalls)))
         (layer (fq468-kv-write-shadow-pin 'layer-seen capture outs))
         (position (fq468-kv-write-shadow-pin 'position-seen capture outs))
         (head (fq468-kv-write-native-pin 'head-seen capture outs))
         (word (fq468-kv-write-native-pin 'word-seen capture outs))
         (epoch (fq468-kv-ddr-write-admission-pin 'epoch-seen issue outs))
         (reference (fq468-kv-write-reference-data
                     head word (fourth key-source) (fourth value-source)
                     (fq468-kv-write-model-exponents key-source)
                     (fq468-kv-write-model-exponents value-source))))
    (implies (and (natp stalls) (natp capture)
                  (fq468-kv-write-model-offer-clock n start gap key-source value-source envs outs)
                  (fq468-kv-write-root-clock capture envs outs)
                  (fq468-kv-write-native-typed-clock capture envs outs)
                  (equal (fq468-kv-write-root-pin 'terminal-seen capture outs) 0)
                  (equal (fq468-kv-write-guard-pin 'write-ready capture outs) 1)
                  (fq468-kv-guard-write-captured-clock capture envs outs)
                  (fq468-kv-guard-owned-write-window stalls first-owned envs outs)
                  (fq468-kv-guard-boundary-write-clock issue envs outs)
                  (fq468-kv-ddr-write-admission-clock issue envs outs)
                  (equal (fq468-kv-guard-boundary-pin 'request-ready issue outs) 1))
             (and (equal (fq468-kv-ddr-write-admission-pin 'request-take issue outs) 1)
                  (equal (fq468-kv-ddr-write-admission-pin 'fifo-data issue outs)
                         (fq468-kv-ddr-write-packet epoch layer position head word
                                                   (fq468-kv-write-shadow-address layer position head word)
                                                   reference)))))
  :hints (("Goal"
           :use (fq468-g50-kv-integrity-guard-accepts-the-modeled-typed-record
                 (:instance fq468-g50-kv-ddr-packet-retains-the-record-from-the-guard-source-handshake
                   (k (+ start (* 2 n) (* 2 gap))) (n stalls))
                 (:instance fq468-g50-kv-ddr-boundary-address-belongs-to-the-preserved-record
                   (k (+ start (* 2 n) (* 2 gap))) (n stalls)))
           :in-theory
           (e/d (fq468-kv-guard-source-write fq468-kv-write-guard-descriptor fq468-kv-ddr-packet-for-record)
                (fq468-outputs fq468-kv-write-model-offer-clock fq468-kv-write-root-clock
                 fq468-kv-write-native-typed-clock fq468-kv-write-root-pin fq468-kv-write-guard-pin
                 fq468-kv-guard-write-captured-clock fq468-kv-guard-owned-write-window
                 fq468-kv-guard-boundary-write-clock fq468-kv-ddr-write-admission-clock
                 fq468-kv-guard-boundary-pin fq468-kv-ddr-write-admission-pin
                 fq468-kv-write-native-pin fq468-kv-write-shadow-pin fq468-kv-ddr-write-packet
                 fq468-kv-write-reference-data fq468-kv-write-model-exponents fq468-kv-write-shadow-address))
           :do-not-induct t))
  :rule-classes nil)
