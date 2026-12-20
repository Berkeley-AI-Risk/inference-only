(in-package "SV")

(include-book "kv-stage-native-memory-cell" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-stage-native-write-contacts" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-stage-memory-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-kv-stage-native-coordinate-cell (coordinate k outs)
  (fq468-kv-stage-native-lane-cell (loghead 4 coordinate) (logtail 4 coordinate) k outs))

(defund fq468-kv-stage-native-memory-sample (coordinate k envs outs)
  (and (fq468-kv-stage-native-gate-clock k envs outs)
       (fq468-kv-stage-native-lane-write-clock (loghead 4 coordinate) k envs outs)
       (implies (fq468-kv-stage-takes-pair (fq468-kv-stage-native-writer-view) k outs)
                (fq468-kv-stage-native-payload-is-legal k outs))))

(local (defun fq468-kv-stage-lane-map-theory (cases)
  (if (endp cases)
      nil
    (cons (caadar cases) (fq468-kv-stage-lane-map-theory (cdr cases))))))

(local (make-event
  `(defthm fq468-kv-stage-lanes-share-the-physical-gate-and-writer
     (implies (member-equal lane '(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15))
              (let ((map (fq468-kv-stage-native-lane-map lane))
                    (writer (fq468-kv-stage-native-writer-view)))
                (and (equal (fq468-projection-tile-pin 'write-seen map k outs)
                            (fq468-kv-stage-native-gate-pin 'write k outs))
                     (equal (fq468-projection-tile-pin 'coordinate-seen map k outs)
                            (fq468-kv-stage-native-gate-pin 'expected-seen k outs))
                     (equal (fq468-projection-tile-pin 'key-seen map k outs)
                            (fq468-projection-tile-pin 'key writer k outs))
                     (equal (fq468-projection-tile-pin 'value-seen map k outs)
                            (fq468-projection-tile-pin 'value writer k outs)))))
     :hints (("Goal" :in-theory
              (e/d (fq468-kv-stage-native-lane-map fq468-kv-stage-native-gate-pin
                    fq468-kv-stage-memory-write-view-fsm-output-map
                    fq468-kv-stage-native-writer-view fq468-kv-stage-paired-ports-fsm-output-map
                    fq468-projection-tile-pin
                    ,@(fq468-kv-stage-lane-map-theory
                       (fq468-kv-stage-lane-cases 0 16 "-PORTS-FSM-OUTPUT-MAP")))
                   (lhs-eval-zx lhs-eval-zx-of-cons nth))
              :do-not-induct t))
     :rule-classes nil)))

(local (defthm fq468-kv-stage-four-bit-lane-is-in-the-lane-map
  (implies (unsigned-byte-p 4 lane)
           (member-equal lane '(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p) :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-kv-stage-coordinate-produces-a-lane-and-an-address
  (implies (unsigned-byte-p 7 coordinate)
           (and (member-equal (loghead 4 coordinate) '(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15))
                (unsigned-byte-p 3 (logtail 4 coordinate))))
  :hints (("Goal"
           :use ((:instance fq468-kv-stage-four-bit-lane-is-in-the-lane-map
                   (lane (loghead 4 coordinate))))
           :in-theory (disable member-equal acl2::member-of-cons loghead logtail)))
  :rule-classes nil))

(local (defthm fq468-kv-stage-equal-lane-and-address-imply-equal-coordinate
  (implies (and (unsigned-byte-p 7 a) (unsigned-byte-p 7 b)
                (equal (loghead 4 a) (loghead 4 b))
                (equal (logtail 4 a) (logtail 4 b)))
           (equal a b))
  :hints (("Goal"
           :use ((:instance bitops::logapp-of-logtail (n 4) (x a))
                 (:instance bitops::logapp-of-logtail (n 4) (x b))
                 (:instance bitops::logapp-of-loghead (n 4) (m 4) (x a) (y (logtail 4 a)))
                 (:instance bitops::logapp-of-loghead (n 4) (m 4) (x b) (y (logtail 4 b))))
           :in-theory (disable bitops::logapp-of-logtail bitops::logapp-of-loghead loghead logtail logapp)
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-kv-stage-physical-pack-equals-the-signed-pair-pack
  (implies (unsigned-byte-p 16 value)
           (equal (fq468-kv-stage-packed-pair (logext 16 key) (logext 16 value))
                  (logapp 16 key value)))
  :hints (("Goal"
           :use ((:instance bitops::logapp-of-loghead (n 16) (m 16) (x (logext 16 key)) (y value))
                 (:instance bitops::logapp-of-loghead (n 16) (m 16) (x key) (y value)))
           :in-theory (e/d (fq468-kv-stage-packed-pair bitops::cancel-logext-under-loghead
                            acl2::loghead-identity)
                           (bitops::logapp-of-loghead logext loghead logapp))
           :do-not-induct t))))

(local (defthm fq468-g50-kv-stage-memory-gate-follows-the-writer-on-qualified-samples
  (let* ((outs (fq468-outputs envs initst))
         (take (fq468-kv-stage-takes-pair (fq468-kv-stage-native-writer-view) k outs)))
    (implies (fq468-kv-stage-native-memory-sample coordinate k envs outs)
             (equal (fq468-kv-stage-native-gate-pin 'write k outs) (if take 1 0))))
  :hints (("Goal"
           :use (fq468-g50-kv-stage-legal-acceptance-enables-the-cache-memory
                 fq468-g50-kv-stage-no-acceptance-disables-the-cache-memory)
           :in-theory (enable fq468-kv-stage-native-memory-sample)
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-kv-stage-acceptance-updates-its-physical-coordinate-cell
  (let* ((outs (fq468-outputs envs initst))
         (writer (fq468-kv-stage-native-writer-view))
         (pair (fq468-kv-stage-pair writer k outs))
         (old (fq468-kv-stage-native-coordinate-cell coordinate k outs))
         (hit (and (fq468-kv-stage-takes-pair writer k outs) (equal (first pair) coordinate))))
    (implies (and (unsigned-byte-p 7 coordinate)
                  (fq468-kv-stage-native-memory-sample coordinate k envs outs)
                  (or hit (integerp old)))
             (equal (fq468-kv-stage-native-coordinate-cell coordinate (+ 2 k) outs)
                    (if hit (fq468-kv-stage-packed-pair (second pair) (third pair)) old))))
  :hints (("Goal"
           :use (fq468-kv-stage-coordinate-produces-a-lane-and-an-address
                 fq468-g50-kv-stage-memory-gate-follows-the-writer-on-qualified-samples
                 (:instance fq468-kv-stage-lanes-share-the-physical-gate-and-writer
                   (lane (loghead 4 coordinate)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-kv-stage-equal-lane-and-address-imply-equal-coordinate
                   (a (fq468-kv-stage-native-gate-pin 'expected-seen k (fq468-outputs envs initst)))
                   (b coordinate))
                 (:instance fq468-g50-kv-stage-sampled-lane-updates-its-watched-cell
                   (lane (loghead 4 coordinate)) (address (logtail 4 coordinate))))
           :in-theory
           (e/d (fq468-kv-stage-native-coordinate-cell fq468-kv-stage-native-lane-cell-known
                 fq468-kv-stage-native-lane-next-cell fq468-kv-stage-native-lane-hit
                 fq468-kv-stage-native-memory-sample fq468-kv-stage-native-payload-is-legal fq468-kv-stage-pair)
                (fq468-kv-stage-packed-pair fq468-kv-stage-native-lane-write-clock
                 fq468-kv-stage-native-gate-clock fq468-kv-stage-native-gate-pin
                 fq468-kv-stage-native-lane-map fq468-kv-stage-native-writer-view fq468-outputs
                 fq468-projection-tile-pin fq468-kv-stage-takes-pair member-equal acl2::member-of-cons
                 loghead logtail logext logapp))
           :do-not-induct t))
  :rule-classes nil)
