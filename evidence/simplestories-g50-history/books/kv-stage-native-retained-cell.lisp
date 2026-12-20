(in-package "SV")

(include-book "kv-stage-native-completion" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthm fq468-g50-kv-stage-retains-the-completed-cell-until-a-new-acceptance
  (let* ((outs (fq468-outputs envs initst))
         (writer (fq468-kv-stage-native-writer-view))
         (datapath (fq468-kv-stage-native-datapath-view))
         (end (+ k (* 2 n))))
    (implies (and (natp n) (natp k) (natp gap) (unsigned-byte-p 7 coordinate)
                  (equal (fq468-projection-tile-pin 'pair-pending datapath k outs) 0)
                  (equal (fq468-projection-tile-pin 'input-done datapath k outs) 0)
                  (equal (fq468-projection-tile-pin 'input-index datapath k outs) 0)
                  (fq468-kv-stage-native-retained-pair-window n k key-source value-source envs outs)
                  (fq468-kv-stage-native-memory-window n k coordinate envs outs)
                  (equal (fq468-projection-tile-pin 'input-done datapath end outs) 1)
                  (fq468-kv-stage-native-memory-window gap end coordinate envs outs)
                  (equal (fq468-kv-stage-accepted-pairs gap end writer outs) nil))
             (equal (fq468-kv-stage-native-coordinate-cell coordinate (+ end (* 2 gap)) outs)
                    (fq468-kv-stage-packed-pair (nth coordinate (fourth key-source))
                                               (nth coordinate (fourth value-source))))))
  :hints (("Goal"
           :use (fq468-g50-kv-stage-completion-stores-every-retained-pair-in-its-physical-cell
                 (:instance fq468-g50-kv-stage-quiet-window-preserves-a-known-physical-cell
                   (k (+ k (* 2 n))) (n gap)))
           :in-theory (e/d (fq468-kv-stage-packed-pair)
                           (fq468-outputs fq468-kv-stage-native-datapath-view fq468-kv-stage-native-writer-view
                            fq468-kv-stage-native-memory-window fq468-kv-stage-native-retained-pair-window
                            fq468-kv-stage-native-coordinate-cell fq468-kv-stage-accepted-pairs
                            fq468-projection-tile-pin logapp loghead nth))
           :do-not-induct t))
  :rule-classes nil)
