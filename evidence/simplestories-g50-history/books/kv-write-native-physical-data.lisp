(in-package "SV")

(include-book "kv-write-native-lanes" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun fq468-kv-write-native-cells (count lane address k outs)
  (if (zp count)
      nil
    (cons (fq468-kv-stage-native-lane-cell lane address k outs)
          (fq468-kv-write-native-cells (1- count) (+ 1 lane) address k outs))))

(defun fq468-kv-write-native-lane-read-window (count lane address k envs outs)
  (if (zp count)
      t
    (and (fq468-kv-stage-native-lane-read-clock lane k envs outs)
         (integerp (fq468-kv-stage-native-lane-cell lane address k outs))
         (fq468-kv-write-native-lane-read-window (1- count) (+ 1 lane) address k envs outs))))

(local (defthm fq468-kv-write-physical-lane-is-in-the-lane-map
  (implies (and (natp lane) (< lane 16))
           (member-equal lane '(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15)))
  :hints (("Goal" :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-kv-write-known-lane-has-a-natural-successor
  (implies (member-equal lane '(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15))
           (natp (+ 1 lane)))
  :hints (("Goal" :in-theory (enable natp member-equal) :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-kv-write-samples-its-physical-lane-list-in-order
  (let* ((outs (fq468-outputs envs initst))
         (address (fq468-kv-write-native-pin 'address k outs)))
    (implies (and (natp count) (natp lane) (<= (+ lane count) 16)
                  (fq468-kv-write-native-lane-read-window count lane address k envs outs))
             (equal (fq468-kv-write-native-pairs count lane k outs)
                    (fq468-kv-write-native-cells count lane address k outs))))
  :hints (("Goal"
           :induct (fq468-kv-write-native-cells count lane
                    (fq468-kv-write-native-pin 'address k (fq468-outputs envs initst))
                    k (fq468-outputs envs initst))
           :in-theory (e/d (natp)
                           (fq468-outputs fq468-kv-write-native-pin fq468-kv-write-native-pair
                            fq468-kv-stage-native-lane-cell fq468-kv-stage-native-lane-read-clock
                            member-equal acl2::member-of-cons))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (fq468-g50-kv-write-samples-the-addressed-physical-lane
                 fq468-kv-write-physical-lane-is-in-the-lane-map
                 fq468-kv-write-known-lane-has-a-natural-successor)))
  :rule-classes nil)

(defthm fq468-g50-kv-write-offers-the-selected-physical-cells-or-exponents
  (let* ((outs (fq468-outputs envs initst))
         (head (fq468-kv-write-native-pin 'head-seen k outs))
         (word (fq468-kv-write-native-pin 'word-seen k outs))
         (address (fq468-kv-write-native-pin 'address k outs))
         (key-exponents (fq468-kv-write-native-pin 'ke-seen k outs))
         (value-exponents (fq468-kv-write-native-pin 've-seen k outs)))
    (implies (and (fq468-kv-write-native-mux-clock k envs outs)
                  (fq468-kv-write-native-lane-read-window 16 0 address k envs outs))
             (and (equal address (logapp 2 word head))
                  (equal (fq468-kv-write-native-pin 'write-valid k outs) 1)
                  (equal (fq468-kv-write-native-pin 'write-data k outs)
                         (if (< word 8)
                             (fq468-kv-write-pack-selected-pairs
                              (fq468-kv-write-native-cells 16 0 (logapp 2 word head) k outs) (<= 4 word))
                           (logapp 8 (logtail (* 8 head) key-exponents)
                                   (loghead 8 (logtail (* 8 head) value-exponents))))))))
  :hints (("Goal"
           :use (fq468-g50-kv-write-presents-the-sampled-lanes-and-exponents
                 (:instance fq468-g50-kv-write-samples-its-physical-lane-list-in-order (count 16) (lane 0)))
           :in-theory (disable fq468-outputs fq468-kv-write-native-pin fq468-kv-write-native-mux-clock
                               fq468-kv-write-native-lane-read-window fq468-kv-write-native-pairs
                               fq468-kv-write-native-cells fq468-kv-write-pack-selected-pairs logapp loghead logtail)
           :do-not-induct t))
  :rule-classes nil)
