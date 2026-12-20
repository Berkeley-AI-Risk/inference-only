(in-package "SV")

(include-book "kv-stage-native-completion" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-stage-native-descriptor" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-reference-word-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-kv-model-source-writeback (stage source envs outs)
  (let ((stalls (first source)) (write (second source)) (mantissas (fourth source)))
    (and (natp write) (equal (len stalls) 128)
         (equal (len mantissas) 128) (fq468-projection-a16-list-p mantissas)
         (fq468-projection-modeled-write-frame-transfers stalls 0 write 128 (third source) mantissas outs)
         (if (equal stage 5)
             (fq468-rotary-scratch-sampled-accepts stalls 5 0 write envs outs)
           (fq468-projection-qkv-sampled-accepts stalls 3 0 write envs outs)))))

(defund fq468-kv-model-source-read-controls (source stage slot k envs outs)
  (let* ((accept (fq468-projection-write-accept-clock slot (first source) (second source)))
         (gap (/ (- k (+ 2 accept)) 2))
         (scratch-role (if (equal stage 5) 2 3)))
    (and (natp k) (natp slot) (< slot 128) (natp gap)
         (equal k (+ 2 accept (* 2 gap)))
         (fq468-projection-qkv-scratch-cell-hold-window gap scratch-role slot (+ 2 accept) envs outs)
         (fq468-projection-qkv-scratch-indexed-read-clock scratch-role slot k envs outs))))

(local (defthm fq468-kv-model-source-signed-frame-has-signed-indexed-words
  (implies (and (natp slot) (< slot (len words)) (fq468-projection-a16-list-p words))
           (signed-byte-p 16 (nth slot words)))
  :hints (("Goal" :induct (nth slot words)
           :in-theory (e/d (fq468-projection-a16-list-p nth) (signed-byte-p))))
  :rule-classes nil))

(local (defthm fq468-kv-model-writeback-qualifies-a-retained-read
  (implies (and (fq468-kv-model-source-writeback stage source envs outs)
                (fq468-kv-model-source-read-controls source stage slot k envs outs))
           (fq468-kv-native-source-read-window source stage slot k envs outs))
  :hints (("Goal"
           :use ((:instance fq468-kv-model-source-signed-frame-has-signed-indexed-words
                   (words (fourth source))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(fq468-kv-model-source-writeback fq468-kv-model-source-read-controls
                                        fq468-kv-native-source-read-window))
           :do-not-induct t))
  :rule-classes nil))

(defund fq468-kv-model-pair-read-clock (key-source value-source k envs outs)
  (let ((slot (fq468-kv-native-stage-pin 'row-seen k outs)))
    (and (fq468-kv-native-released-clock k envs outs)
         (equal (fq468-kv-native-stage-pin 'started-seen k outs) 1)
         (if (equal (fq468-projection-tile-pin 'read (fq468-kv-stage-native-key-view) k outs) 1)
             (and (fq468-kv-model-source-read-controls key-source 5 slot k envs outs)
                  (fq468-kv-model-source-read-controls value-source 3 slot k envs outs))
           (fq468-kv-scratch-pair-latch-hold-clock k envs outs)))))

(defun fq468-kv-model-pair-read-window (n k key-source value-source envs outs)
  (if (zp n)
      t
    (and (fq468-kv-model-pair-read-clock key-source value-source k envs outs)
         (fq468-kv-model-pair-read-window (1- n) (+ 2 k) key-source value-source envs outs))))

(local (defthm fq468-kv-model-pair-read-qualifies-the-native-clock
  (implies (and (fq468-kv-model-source-writeback 5 key-source envs outs)
                (fq468-kv-model-source-writeback 3 value-source envs outs)
                (fq468-kv-model-pair-read-clock key-source value-source k envs outs))
           (fq468-kv-stage-native-retained-pair-clock key-source value-source k envs outs))
  :hints (("Goal"
           :use ((:instance fq468-kv-model-writeback-qualifies-a-retained-read
                   (stage 5) (source key-source) (slot (fq468-kv-native-stage-pin 'row-seen k outs)))
                 (:instance fq468-kv-model-writeback-qualifies-a-retained-read
                   (stage 3) (source value-source) (slot (fq468-kv-native-stage-pin 'row-seen k outs))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(fq468-kv-model-pair-read-clock fq468-kv-stage-native-retained-pair-clock))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-kv-model-pair-reads-follow-the-two-written-frames
  (implies (and (fq468-kv-model-source-writeback 5 key-source envs outs)
                (fq468-kv-model-source-writeback 3 value-source envs outs)
                (fq468-kv-model-pair-read-window n k key-source value-source envs outs))
           (fq468-kv-stage-native-retained-pair-window n k key-source value-source envs outs))
  :hints (("Goal" :induct (fq468-kv-model-pair-read-window n k key-source value-source envs outs)
           :in-theory (disable (tau-system) fq468-kv-model-source-writeback fq468-kv-model-pair-read-clock
                               fq468-kv-stage-native-retained-pair-clock)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use fq468-kv-model-pair-read-qualifies-the-native-clock))
  :rule-classes nil)

(defthm fq468-g50-kv-staging-stores-the-normalized-key-and-value-pair
  (let* ((outs (fq468-outputs envs initst))
         (datapath (fq468-kv-stage-native-datapath-view))
         (end (+ k (* 2 n))))
    (implies (and (natp n) (natp k) (unsigned-byte-p 7 coordinate)
                  (equal (fq468-projection-tile-pin 'pair-pending datapath k outs) 0)
                  (equal (fq468-projection-tile-pin 'input-done datapath k outs) 0)
                  (equal (fq468-projection-tile-pin 'input-index datapath k outs) 0)
                  (fq468-kv-model-source-writeback 5 key-source envs outs)
                  (fq468-kv-model-source-writeback 3 value-source envs outs)
                  (fq468-kv-model-pair-read-window n k key-source value-source envs outs)
                  (fq468-kv-stage-native-memory-window n k coordinate envs outs)
                  (equal (fq468-projection-tile-pin 'input-done datapath end outs) 1))
             (equal (fq468-kv-stage-native-coordinate-cell coordinate end outs)
                    (fq468-kv-stage-packed-pair (nth coordinate (fourth key-source))
                                               (nth coordinate (fourth value-source))))))
  :hints (("Goal"
           :use ((:instance fq468-kv-model-pair-reads-follow-the-two-written-frames
                   (outs (fq468-outputs envs initst)))
                 fq468-g50-kv-stage-completion-stores-every-retained-pair-in-its-physical-cell)
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
