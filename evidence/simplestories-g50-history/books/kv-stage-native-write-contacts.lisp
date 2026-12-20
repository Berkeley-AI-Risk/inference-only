(in-package "SV")

(include-book "kv-stage-memory-write-disabled" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-stage-native-contacts" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-kv-stage-native-gate-pin (name k outs)
  (fq468-projection-tile-pin name (fq468-kv-stage-memory-write-view-fsm-output-map) k outs))

(defund fq468-kv-stage-native-payload-is-legal (k outs)
  (let* ((writer (fq468-kv-stage-native-writer-view))
         (expected (fq468-kv-stage-native-gate-pin 'expected-seen k outs))
         (coordinate (fq468-projection-tile-pin 'coordinate writer k outs))
         (key (fq468-projection-tile-pin 'key writer k outs))
         (value (fq468-projection-tile-pin 'value writer k outs)))
    (and (unsigned-byte-p 7 coordinate)
         (equal coordinate expected)
         (equal (fq468-projection-tile-pin 'last writer k outs)
                (if (equal expected 127) 1 0))
         (unsigned-byte-p 16 key)
         (unsigned-byte-p 16 value)
         (not (equal key #x8000))
         (not (equal value #x8000)))))

(defund fq468-kv-stage-native-gate-clock (k envs outs)
  (let ((writer (fq468-kv-stage-native-writer-view)))
    (and (fq468-clock (fq468-kv-stage-memory-write-view-fsm-constraints) k envs outs)
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'payload-valid writer k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'payload-ready writer k outs)))))

(local (defthm fq468-kv-stage-low-sample-carries-no-overrides
  (implies (svex-envlists-ovtestsimilar (take 3 samples) '(nil nil nil))
           (svex-envlists-ovtestsimilar (take 1 samples) '(nil)))
  :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)))
  :rule-classes nil))

(defthm fq468-g50-kv-stage-legal-acceptance-enables-the-cache-memory
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-kv-stage-native-gate-clock k envs outs)
                  (fq468-kv-stage-takes-pair (fq468-kv-stage-native-writer-view) k outs)
                  (fq468-kv-stage-native-payload-is-legal k outs))
             (equal (fq468-kv-stage-native-gate-pin 'write k outs) 1)))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-stage-memory-writes-only-a-legal-accepted-pair (base-cycle k))
                 (:instance fq468-kv-stage-low-sample-carries-no-overrides (samples (nthcdr k envs))))
           :in-theory (e/d (fq468-kv-stage-native-gate-clock fq468-kv-stage-native-payload-is-legal
                            fq468-kv-stage-takes-pair fq468-kv-stage-native-gate-pin
                            fq468-kv-stage-native-writer-view fq468-kv-stage-paired-ports-fsm-output-map
                            fq468-kv-stage-memory-write-view-fsm-output-map fq468-projection-tile-pin
                            fq468-clock fq468-outputs)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take unsigned-byte-p svex-envlists-ovtestsimilar
                            lhprobe-constraintlist-overridemux-eval
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-kv-stage-no-acceptance-disables-the-cache-memory
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-kv-stage-native-gate-clock k envs outs)
                  (not (fq468-kv-stage-takes-pair (fq468-kv-stage-native-writer-view) k outs)))
             (equal (fq468-kv-stage-native-gate-pin 'write k outs) 0)))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-stage-memory-write-stays-disabled-without-an-acceptance (base-cycle k))
                 (:instance fq468-kv-stage-low-sample-carries-no-overrides (samples (nthcdr k envs))))
           :in-theory (e/d (fq468-kv-stage-native-gate-clock fq468-kv-stage-takes-pair fq468-kv-stage-native-gate-pin
                            fq468-kv-stage-native-writer-view fq468-kv-stage-paired-ports-fsm-output-map
                            fq468-kv-stage-memory-write-view-fsm-output-map fq468-projection-tile-pin
                            fq468-clock fq468-outputs unsigned-byte-p integer-range-p)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                            nth nthcdr take svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)
