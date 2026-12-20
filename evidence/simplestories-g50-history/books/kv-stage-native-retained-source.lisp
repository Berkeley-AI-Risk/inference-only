(in-package "SV")

(include-book "kv-stage-native-scratch-contacts" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "rotary-normalizer-result-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

; A source names the modeled normalizer write schedule, first clock,
; selected exponent, and complete signed mantissa frame.
(defund fq468-kv-native-source-read-window (source stage slot k envs outs)
  (let* ((stalls (first source)) (write (second source))
         (accept (fq468-projection-write-accept-clock slot stalls write))
         (gap (/ (- k (+ 2 accept)) 2))
         (scratch-role (if (equal stage 5) 2 3)))
    (and (natp k) (natp write) (natp slot) (< slot 128) (natp gap)
         (equal k (+ 2 accept (* 2 gap)))
         (equal (len stalls) 128)
         (signed-byte-p 16 (nth slot (fourth source)))
         (fq468-projection-modeled-write-frame-transfers
          stalls 0 write 128 (third source) (fourth source) outs)
         (if (equal stage 5)
             (fq468-rotary-scratch-sampled-accepts stalls 5 0 write envs outs)
           (fq468-projection-qkv-sampled-accepts stalls 3 0 write envs outs))
         (fq468-projection-qkv-scratch-cell-hold-window gap scratch-role slot (+ 2 accept) envs outs)
         (fq468-projection-qkv-scratch-indexed-read-clock scratch-role slot k envs outs))))

(local (defthm fq468-kv-model-signed-word-survives-the-sixteen-bit-port
  (implies (signed-byte-p 16 word)
           (equal (logext 16 (loghead 16 word)) word))
  :hints (("Goal" :in-theory (e/d (bitops::cancel-loghead-under-logext acl2::logext-identity)
                                 (loghead logext))))
  :rule-classes nil))

(defthm fq468-g50-kv-native-source-read-delivers-its-retained-signed-mantissa
  (let* ((outs (fq468-outputs envs initst))
         (view (if (equal stage 5) (fq468-kv-stage-native-key-view) (fq468-kv-stage-native-value-view))))
    (implies (and (member-equal stage '(3 5))
                  (fq468-kv-native-source-read-window source stage slot k envs outs))
             (equal (logext 16 (fq468-projection-tile-pin 'read-word view (+ 2 k) outs))
                    (nth slot (fourth source)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-rotary-scratch-read-returns-the-retained-normalizer-mantissa
                   (stage 5) (write (second source)) (stalls (first source))
                   (exponent (third source)) (mantissas (fourth source))
                   (gap (/ (- k (+ 2 (fq468-projection-write-accept-clock slot (first source) (second source)))) 2)))
                 (:instance fq468-projection-indexed-normalizer-transfer-supplies-its-physical-scratch-sample
                   (stage 3) (offset slot) (start-slot 0) (k (second source)) (stalls (first source))
                   (exponent (third source)) (mantissas (fourth source)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-projection-qkv-scratch-read-returns-its-held-normalizer-result
                   (stage 3) (k (fq468-projection-write-accept-clock slot (first source) (second source)))
                   (gap (/ (- k (+ 2 (fq468-projection-write-accept-clock slot (first source) (second source)))) 2))
                   (exponent (loghead 8 (third source))) (mantissa (loghead 16 (nth slot (fourth source)))))
                 (:instance fq468-g50-kv-stage-reads-the-same-sampled-ports-as-the-scratch-proofs
                   (k (+ 2 k)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-kv-model-signed-word-survives-the-sixteen-bit-port
                   (word (nth slot (fourth source)))))
           :in-theory (e/d (fq468-kv-native-source-read-window fq468-rotary-scratch-output-map
                            fq468-projection-qkv-scratch-map bitops::unsigned-byte-p-of-loghead)
                           (fq468-outputs fq468-projection-write-accept-clock fq468-projection-modeled-write-frame-transfers
                            fq468-rotary-scratch-sampled-accepts fq468-projection-qkv-sampled-accepts
                            fq468-projection-qkv-scratch-cell-hold-window fq468-projection-qkv-scratch-indexed-read-clock
                            fq468-kv-stage-native-key-view fq468-kv-stage-native-value-view
                            fq468-projection-scratch-sampled-write fq468-projection-qkv-scratch-write-context
                            fq468-projection-qkv-scratch-constraints fq468-projection-tile-pin fq468-frame-buffer-pin
                            fq468-projection-write-pin fq468-projection-written-result nth loghead logext unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-kv-stage-native-retained-pair-clock (key-source value-source k envs outs)
  (let ((slot (fq468-kv-native-stage-pin 'row-seen k outs)))
    (and (fq468-kv-native-released-clock k envs outs)
         (equal (fq468-kv-native-stage-pin 'started-seen k outs) 1)
         (if (equal (fq468-projection-tile-pin 'read (fq468-kv-stage-native-key-view) k outs) 1)
             (and (fq468-kv-native-source-read-window key-source 5 slot k envs outs)
                  (fq468-kv-native-source-read-window value-source 3 slot k envs outs))
           (fq468-kv-scratch-pair-latch-hold-clock k envs outs)))))

(defthm fq468-g50-kv-stage-native-retained-pair-clock-supplies-the-ordered-consumer
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-kv-stage-native-retained-pair-clock key-source value-source k envs outs)
             (fq468-kv-stage-clock
              (fq468-kv-stage-native-datapath-view) (fq468-kv-stage-native-writer-view)
              (fq468-kv-stage-native-key-view) (fq468-kv-stage-native-value-view)
              (fourth key-source) (fourth value-source) k outs)))
  :hints (("Goal"
           :use (fq468-g50-live-kv-stage-clock-derives-the-paired-cache-contacts
                 fq468-g50-kv-stage-no-read-keeps-the-defined-pair-at-the-cache-ports
                 (:instance fq468-g50-kv-native-source-read-delivers-its-retained-signed-mantissa
                   (source key-source) (stage 5) (slot (fq468-kv-native-stage-pin 'row-seen k (fq468-outputs envs initst))))
                 (:instance fq468-g50-kv-native-source-read-delivers-its-retained-signed-mantissa
                   (source value-source) (stage 3) (slot (fq468-kv-native-stage-pin 'row-seen k (fq468-outputs envs initst)))))
           :in-theory (e/d (fq468-kv-stage-native-retained-pair-clock fq468-kv-stage-clock
                            fq468-kv-native-stage-pin fq468-kv-stage-native-datapath-view fq468-projection-tile-pin
                            fq468-kv-stage-paired-ports-fsm-output-map)
                           (fq468-outputs fq468-kv-native-released-clock fq468-kv-stage-clock-contacts
                            fq468-kv-native-source-read-window fq468-kv-scratch-pair-latch-hold-clock
                            fq468-kv-stage-native-key-view fq468-kv-stage-native-value-view fq468-kv-stage-native-writer-view
                            lhs-eval-zx lhs-eval-zx-of-cons nth logext))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-kv-stage-native-retained-pair-window (n k key-source value-source envs outs)
  (if (zp n)
      t
    (and (fq468-kv-stage-native-retained-pair-clock key-source value-source k envs outs)
         (fq468-kv-stage-native-retained-pair-window (1- n) (+ 2 k) key-source value-source envs outs))))

(local (defthm fq468-g50-kv-stage-native-pair-window-instantiates-the-ordered-history
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-kv-stage-native-retained-pair-window n k key-source value-source envs outs)
             (fq468-kv-stage-window
              n k (fq468-kv-stage-native-datapath-view) (fq468-kv-stage-native-writer-view)
              (fq468-kv-stage-native-key-view) (fq468-kv-stage-native-value-view)
              (fourth key-source) (fourth value-source) outs)))
  :hints (("Goal" :induct (fq468-kv-stage-native-retained-pair-window n k key-source value-source envs (fq468-outputs envs initst))
           :in-theory (disable fq468-outputs fq468-kv-stage-native-retained-pair-clock fq468-kv-stage-clock)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use fq468-g50-kv-stage-native-retained-pair-clock-supplies-the-ordered-consumer))
  :rule-classes nil))

(defthm fq468-g50-kv-stage-native-completion-accepts-all-retained-pairs-in-order
  (let* ((outs (fq468-outputs envs initst))
         (datapath (fq468-kv-stage-native-datapath-view))
         (writer (fq468-kv-stage-native-writer-view))
         (pairs (fq468-kv-stage-accepted-pairs n k writer outs)))
    (implies (and (natp n) (natp k)
                  (equal (fq468-projection-tile-pin 'pair-pending datapath k outs) 0)
                  (equal (fq468-projection-tile-pin 'input-done datapath k outs) 0)
                  (equal (fq468-projection-tile-pin 'input-index datapath k outs) 0)
                  (fq468-kv-stage-native-retained-pair-window n k key-source value-source envs outs)
                  (equal (fq468-projection-tile-pin 'input-done datapath (+ k (* 2 n)) outs) 1))
             (and (equal (len pairs) 128)
                  (equal pairs (fq468-kv-stage-reference-pairs 128 0 (fourth key-source) (fourth value-source))))))
  :hints (("Goal"
           :use (fq468-g50-kv-stage-native-pair-window-instantiates-the-ordered-history
                 (:instance fq468-kv-stage-completion-retires-all-coordinate-pairs
                   (datapath (fq468-kv-stage-native-datapath-view)) (writer (fq468-kv-stage-native-writer-view))
                   (key-ram (fq468-kv-stage-native-key-view)) (value-ram (fq468-kv-stage-native-value-view))
                   (keys (fourth key-source)) (values (fourth value-source)) (outs (fq468-outputs envs initst))))
           :in-theory (disable fq468-outputs fq468-kv-stage-native-retained-pair-window fq468-kv-stage-window
                               fq468-kv-stage-accepted-pairs fq468-kv-stage-reference-pairs fq468-projection-tile-pin
                               fq468-kv-stage-native-datapath-view fq468-kv-stage-native-writer-view
                               fq468-kv-stage-native-key-view fq468-kv-stage-native-value-view)
           :do-not-induct t))
  :rule-classes nil)
