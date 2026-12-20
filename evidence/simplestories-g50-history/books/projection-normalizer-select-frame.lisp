(in-package "SV")

(include-book "projection-normalizer-qkv-select-sweep" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm fq468-projection-select-frame-countdown-address-is-legal
  (implies (and (posp count) (<= count 682))
           (and (unsigned-byte-p 10 (1- count)) (< (1- count) 682)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p)))
  :rule-classes nil))

(defthm fq468-g50-projection-select-sweep-keeps-the-entire-model-frame
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp slots) (natp count) (<= count 682) (natp k)
                  (fq468-projection-ram-holds-model-slots count k records outs)
                  (fq468-projection-select-clock-window slots k envs outs))
             (fq468-projection-ram-holds-model-slots count (+ k (* 8 slots)) records outs)))
  :hints (("Goal"
           :induct (fq468-projection-select-model-state count count records)
           :in-theory (disable fq468-outputs fq468-projection-select-clock-window
                               fq468-projection-record-slot fq468-projection-latest-input-word
                               unsigned-byte-p)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (fq468-projection-select-frame-countdown-address-is-legal
                 (:instance fq468-g50-projection-select-sweep-retains-each-captured-record
                   (watched (1- count))))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-projection-fixed-qkv-frame-survives-the-complete-select-sweep
  (let* ((outs (fq468-outputs envs initst))
         (groups (fq468-qkv-native-frame-groups schedule layer job 0 image))
         (total (if (equal job 0) 256 128))
         (n (fq468-projection-frame-clocks groups))
         (records (fq468-projection-frame-model-rows groups 0 total xs input-exp))
         (scan (+ k (* 2 n))))
    (implies (and (natp k) (natp n) (member-equal job '(0 1 2))
                  (equal (len schedule) (fq468-fixed-projection-groups job))
                  (fq468-projection-native-frame-window groups k 0 total xs input-exp envs outs)
                  (fq468-projection-ordered-capture-window n k envs outs)
                  (fq468-projection-select-clock-window total scan envs outs))
             (fq468-projection-ram-holds-model-slots total (+ scan (* 8 total)) records outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-projection-captured-model-frame-establishes-all-select-ram-slots
                    (count (if (equal job 0) 256 128)))
                 (:instance fq468-g50-projection-select-sweep-keeps-the-entire-model-frame
                    (count (if (equal job 0) 256 128)) (slots (if (equal job 0) 256 128))
                    (k (+ k (* 2 (fq468-projection-frame-clocks
                                  (fq468-qkv-native-frame-groups schedule layer job 0 image)))))
                    (records (fq468-projection-frame-model-rows
                              (fq468-qkv-native-frame-groups schedule layer job 0 image)
                              0 (if (equal job 0) 256 128) xs input-exp))))
           :in-theory (disable fq468-outputs fq468-projection-frame-clocks
                               fq468-qkv-native-frame-groups fq468-projection-native-frame-window
                               fq468-projection-ordered-capture-window fq468-projection-frame-model-rows
                               fq468-projection-ram-holds-model-slots fq468-projection-select-clock-window)
           :do-not-induct t))
  :rule-classes nil)
