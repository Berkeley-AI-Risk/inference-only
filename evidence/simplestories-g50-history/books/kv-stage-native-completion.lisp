(in-package "SV")

(include-book "kv-stage-native-memory-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-stage-native-retained-source" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthm fq468-g50-kv-stage-completion-stores-every-retained-pair-in-its-physical-cell
  (let* ((outs (fq468-outputs envs initst))
         (datapath (fq468-kv-stage-native-datapath-view))
         (end (+ k (* 2 n))))
    (implies (and (natp n) (natp k) (unsigned-byte-p 7 coordinate)
                  (equal (fq468-projection-tile-pin 'pair-pending datapath k outs) 0)
                  (equal (fq468-projection-tile-pin 'input-done datapath k outs) 0)
                  (equal (fq468-projection-tile-pin 'input-index datapath k outs) 0)
                  (fq468-kv-stage-native-retained-pair-window n k key-source value-source envs outs)
                  (fq468-kv-stage-native-memory-window n k coordinate envs outs)
                  (equal (fq468-projection-tile-pin 'input-done datapath end outs) 1))
             (equal (fq468-kv-stage-native-coordinate-cell coordinate end outs)
                    (fq468-kv-stage-packed-pair (nth coordinate (fourth key-source))
                                               (nth coordinate (fourth value-source))))))
  :hints (("Goal"
           :use (fq468-g50-kv-stage-native-completion-accepts-all-retained-pairs-in-order
                 (:instance fq468-g50-kv-stage-first-write-establishes-the-physical-cell-history (known nil))
                 (:instance fq468-kv-reference-cell-fold-keeps-the-indexed-pair
                   (count 128) (row 0) (keys (fourth key-source)) (values (fourth value-source)) (cell nil)))
           :in-theory (e/d (fq468-kv-stage-packed-pair unsigned-byte-p integer-range-p)
                           (fq468-outputs fq468-kv-stage-native-datapath-view fq468-kv-stage-native-writer-view
                            fq468-kv-stage-native-retained-pair-window fq468-kv-stage-native-memory-window
                            fq468-kv-stage-native-coordinate-cell fq468-kv-stage-accepted-pairs
                            fq468-kv-stage-memory-fold fq468-kv-stage-reference-pairs fq468-projection-tile-pin
                            nth logapp loghead))
           :do-not-induct t))
  :rule-classes nil)
