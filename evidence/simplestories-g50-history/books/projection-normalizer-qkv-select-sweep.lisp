(in-package "SV")

(include-book "projection-normalizer-select-sweep" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-model-slots" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-select-entry" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm fq468-projection-legal-ram-index-is-10-bits
  (implies (and (natp slot) (< slot 682))
           (unsigned-byte-p 10 slot))
  :hints (("Goal" :in-theory (enable unsigned-byte-p)))))

(defthm fq468-g50-projection-captured-model-frame-establishes-all-select-ram-slots
  (let* ((outs (fq468-outputs envs initst))
         (groups (fq468-qkv-native-frame-groups schedule layer job 0 image))
         (total (if (equal job 0) 256 128))
         (n (fq468-projection-frame-clocks groups))
         (records (fq468-projection-frame-model-rows groups 0 total xs input-exp)))
    (implies (and (natp k) (natp n) (natp count) (<= count total)
                  (member-equal job '(0 1 2))
                  (equal (len schedule) (fq468-fixed-projection-groups job))
                  (fq468-projection-native-frame-window groups k 0 total xs input-exp envs outs)
                  (fq468-projection-ordered-capture-window n k envs outs))
             (fq468-projection-ram-holds-model-slots count (+ k (* 2 n)) records outs)))
  :hints (("Goal"
           :induct (fq468-projection-select-model-state
                    count (if (equal job 0) 256 128)
                    (fq468-projection-frame-model-rows
                     (fq468-qkv-native-frame-groups schedule layer job 0 image)
                     0 (if (equal job 0) 256 128) xs input-exp))
           :in-theory (disable fq468-outputs fq468-projection-frame-clocks
                               fq468-qkv-native-frame-groups fq468-projection-native-frame-window
                               fq468-projection-ordered-capture-window fq468-projection-frame-model-rows
                               fq468-projection-latest-input-word fq468-projection-record-slot unsigned-byte-p)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-projection-legal-ram-index-is-10-bits (slot (1- count)))
                 (:instance fq468-qkv-every-fixed-model-slot-has-a-packed-input-word (slot (1- count)))
                 (:instance fq468-g50-projection-normalizer-captures-the-fixed-qkv-model-frame-in-physical-ram
                    (slot (1- count))))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-projection-fixed-qkv-select-sweep-installs-the-complete-model-state
  (let* ((outs (fq468-outputs envs initst))
         (groups (fq468-qkv-native-frame-groups schedule layer job 0 image))
         (total (if (equal job 0) 256 128))
         (n (fq468-projection-frame-clocks groups))
         (records (fq468-projection-frame-model-rows groups 0 total xs input-exp))
         (scan (+ k (* 2 n)))
         (after (+ scan (* 8 total))))
    (implies (and (natp k) (posp n) (member-equal job '(0 1 2))
                  (equal (len schedule) (fq468-fixed-projection-groups job))
                  (fq468-projection-native-frame-window groups k 0 total xs input-exp envs outs)
                  (fq468-projection-ordered-capture-window n k envs outs)
                  (fq468-projection-final-capture-clock (+ k (* 2 (1- n))) total envs outs)
                  (fq468-projection-select-clock-window total scan envs outs))
             (and (equal (fq468-projection-fit-sweep-state after outs)
                         (fq468-projection-select-model-state total total records))
                  (unsigned-byte-p 8 (fq468-projection-fit-pin 'candidate-seen after outs))
                  (equal (fq468-projection-fit-pin 'next-all-fit after outs) 1))))
  :hints (("Goal"
           :use ((:instance fq468-g50-projection-captured-model-frame-establishes-all-select-ram-slots
                    (count (if (equal job 0) 256 128)))
                 (:instance fq468-g50-projection-final-capture-establishes-the-select-sweep-seed
                    (k (+ k (* 2 (1- (fq468-projection-frame-clocks
                                      (fq468-qkv-native-frame-groups schedule layer job 0 image))))))
                    (rows (if (equal job 0) 256 128)))
                 (:instance fq468-g50-projection-select-sweep-follows-the-captured-model-records
                    (k (+ k (* 2 (fq468-projection-frame-clocks
                                  (fq468-qkv-native-frame-groups schedule layer job 0 image)))))
                    (slots (if (equal job 0) 256 128)) (rows (if (equal job 0) 256 128))
                    (records (fq468-projection-frame-model-rows
                              (fq468-qkv-native-frame-groups schedule layer job 0 image)
                              0 (if (equal job 0) 256 128) xs input-exp))))
           :in-theory (disable fq468-outputs fq468-projection-frame-clocks
                               fq468-qkv-native-frame-groups fq468-projection-native-frame-window
                               fq468-projection-ordered-capture-window fq468-projection-frame-model-rows
                               fq468-projection-ram-holds-model-slots fq468-projection-final-capture-clock
                               fq468-projection-select-clock-window fq468-projection-fit-sweep-state
                               fq468-projection-fit-pin fq468-projection-select-model-state
                               unsigned-byte-p)
           :do-not-induct t))
  :rule-classes nil)
