(in-package "SV")

(include-book "kv-stage-native-retained-cell" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-write-native-physical-data" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-write-model-packing" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-kv-write-stage-source-window (n start gap key-source value-source envs outs)
  (let* ((datapath (fq468-kv-stage-native-datapath-view))
         (writer (fq468-kv-stage-native-writer-view))
         (end (+ start (* 2 n))))
    (and (natp n) (natp start) (natp gap)
         (equal (fq468-projection-tile-pin 'pair-pending datapath start outs) 0)
         (equal (fq468-projection-tile-pin 'input-done datapath start outs) 0)
         (equal (fq468-projection-tile-pin 'input-index datapath start outs) 0)
         (fq468-kv-stage-native-retained-pair-window n start key-source value-source envs outs)
         (equal (fq468-projection-tile-pin 'input-done datapath end outs) 1)
         (equal (fq468-kv-stage-accepted-pairs gap end writer outs) nil))))

(defun fq468-kv-write-model-lane-window (count lane address n start gap envs outs)
  (if (zp count)
      t
    (let* ((coordinate (logapp 4 lane address))
           (end (+ start (* 2 n)))
           (sample (+ end (* 2 gap))))
      (and (fq468-kv-stage-native-memory-window n start coordinate envs outs)
           (fq468-kv-stage-native-memory-window gap end coordinate envs outs)
           (fq468-kv-stage-native-lane-read-clock lane sample envs outs)
           (fq468-kv-write-model-lane-window (1- count) (+ 1 lane) address n start gap envs outs)))))

(local (defthm fq468-kv-write-coordinate-preserves-selected-lane-and-address
  (implies (and (unsigned-byte-p 4 lane) (unsigned-byte-p 3 address))
           (let ((coordinate (logapp 4 lane address)))
             (and (unsigned-byte-p 7 coordinate)
                  (equal (loghead 4 coordinate) lane)
                  (equal (logtail 4 coordinate) address))))
  :hints (("Goal"
           :in-theory (e/d (bitops::unsigned-byte-p-of-logapp bitops::loghead-of-logapp-1
                            bitops::logtail-of-logapp-2 acl2::loghead-identity)
                           (logapp loghead logtail unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-kv-write-modeled-pair-is-a-defined-word
  (unsigned-byte-p 32 (fq468-kv-stage-packed-pair key value))
  :hints (("Goal"
           :in-theory (e/d (fq468-kv-stage-packed-pair bitops::unsigned-byte-p-of-logapp
                            bitops::unsigned-byte-p-of-loghead)
                           (unsigned-byte-p loghead logapp))))))

(local (defthm fq468-g50-kv-write-physical-lane-keeps-the-modeled-pair
  (let* ((outs (fq468-outputs envs initst))
         (end (+ start (* 2 n)))
         (sample (+ end (* 2 gap)))
         (coordinate (logapp 4 lane address)))
    (implies (and (unsigned-byte-p 4 lane) (unsigned-byte-p 3 address)
                  (fq468-kv-write-stage-source-window n start gap key-source value-source envs outs)
                  (fq468-kv-stage-native-memory-window n start coordinate envs outs)
                  (fq468-kv-stage-native-memory-window gap end coordinate envs outs))
             (equal (fq468-kv-stage-native-lane-cell lane address sample outs)
                    (fq468-kv-stage-packed-pair (nth coordinate (fourth key-source))
                                               (nth coordinate (fourth value-source))))))
  :hints (("Goal"
           :use (fq468-kv-write-coordinate-preserves-selected-lane-and-address
                 (:instance fq468-g50-kv-stage-retains-the-completed-cell-until-a-new-acceptance
                   (k start) (coordinate (logapp 4 lane address))))
           :in-theory (e/d (fq468-kv-write-stage-source-window fq468-kv-stage-native-coordinate-cell)
                           (fq468-outputs fq468-kv-stage-native-datapath-view fq468-kv-stage-native-writer-view
                            fq468-kv-stage-native-memory-window fq468-kv-stage-native-retained-pair-window
                            fq468-kv-stage-native-lane-cell fq468-kv-stage-accepted-pairs fq468-projection-tile-pin
                            fq468-kv-stage-packed-pair logapp loghead logtail nth))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-kv-write-lane-window-exposes-the-retained-model-pairs
  (let* ((outs (fq468-outputs envs initst))
         (sample (+ start (* 2 n) (* 2 gap))))
    (implies (and (natp count) (natp lane) (<= (+ lane count) 16)
                  (unsigned-byte-p 3 address)
                  (fq468-kv-write-stage-source-window n start gap key-source value-source envs outs)
                  (fq468-kv-write-model-lane-window count lane address n start gap envs outs))
             (and (fq468-kv-write-native-lane-read-window count lane address sample envs outs)
                  (equal (fq468-kv-write-native-cells count lane address sample outs)
                         (fq468-kv-write-model-pairs count lane address
                                                    (fourth key-source) (fourth value-source))))))
  :hints (("Goal"
           :induct (fq468-kv-write-model-lane-window
                    count lane address n start gap envs (fq468-outputs envs initst))
           :in-theory
           (e/d (natp unsigned-byte-p integer-range-p)
                (fq468-outputs fq468-kv-write-stage-source-window fq468-kv-stage-native-memory-window
                 fq468-kv-stage-native-lane-read-clock fq468-kv-stage-native-lane-cell
                 fq468-kv-stage-packed-pair logapp loghead logtail nth))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use fq468-g50-kv-write-physical-lane-keeps-the-modeled-pair))
  :rule-classes nil)

(defthm fq468-kv-write-model-pair-words-are-defined-at-every-lane
  (fq468-kv-write-defined-pairs (fq468-kv-write-model-pairs count lane address keys values))
  :hints (("Goal"
           :induct (fq468-kv-write-model-pairs count lane address keys values)
           :in-theory (disable fq468-kv-stage-packed-pair unsigned-byte-p logapp nth)))
  :rule-classes nil)
