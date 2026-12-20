(in-package "SV")

(include-book "kv-stage-native-contacts" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-scratch-latch-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-scratch-memory-sampled" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "rotary-scratch-pair" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthm fq468-g50-kv-stage-reads-the-same-sampled-ports-as-the-scratch-proofs
  (let ((key (fq468-kv-stage-native-key-view))
        (value (fq468-kv-stage-native-value-view))
        (key-map (fq468-projection-key-scratch-fsm-output-map))
        (value-map (fq468-projection-value-scratch-fsm-output-map)))
    (and (equal (fq468-projection-tile-pin 'read key k outs) (fq468-frame-buffer-pin key-map 'read-seen k outs))
         (equal (fq468-projection-tile-pin 'read-row key k outs) (fq468-frame-buffer-pin key-map 'read-row-seen k outs))
         (equal (fq468-projection-tile-pin 'read-word key k outs) (fq468-frame-buffer-pin key-map 'next-read-word k outs))
         (equal (fq468-projection-tile-pin 'read value k outs) (fq468-frame-buffer-pin value-map 'read-seen k outs))
         (equal (fq468-projection-tile-pin 'read-row value k outs) (fq468-frame-buffer-pin value-map 'read-row-seen k outs))
         (equal (fq468-projection-tile-pin 'read-word value k outs) (fq468-frame-buffer-pin value-map 'next-read-word k outs))
         (equal (fq468-projection-tile-pin 'stored-exponent key k outs)
                (fq468-rotary-native-selected-exponent 2 k outs))))
  :hints (("Goal"
           :in-theory (e/d (fq468-kv-stage-native-key-view fq468-kv-stage-native-value-view
                            fq468-kv-stage-paired-ports-fsm-output-map
                            fq468-projection-key-scratch-fsm-output-map fq468-projection-value-scratch-fsm-output-map
                            fq468-rotary-native-selected-exponent fq468-rotary-native-operand-pin
                            fq468-rotary-scratch-operands-fsm-output-map
                            fq468-projection-tile-pin fq468-frame-buffer-pin)
                           (lhs-eval-zx lhs-eval-zx-of-cons nth))))
  :rule-classes nil)

(defund fq468-kv-scratch-latch-pin (name k outs)
  (fq468-projection-tile-pin name (fq468-kv-scratch-read-latches-fsm-output-map) k outs))

(defund fq468-kv-scratch-pair-latch-hold-clock (k envs outs)
  (and (fq468-clock (fq468-kv-scratch-read-latches-fsm-constraints) k envs outs)
       (equal (fq468-kv-scratch-latch-pin 'key-enable-seen k outs) 0)
       (equal (fq468-kv-scratch-latch-pin 'value-enable-seen k outs) 0)
       (equal (fq468-kv-scratch-latch-pin 'rise-key-enable-seen (+ 1 k) outs) 0)
       (equal (fq468-kv-scratch-latch-pin 'rise-value-enable-seen (+ 1 k) outs) 0)
       (unsigned-byte-p 16 (fq468-kv-scratch-latch-pin 'key-word-seen k outs))
       (unsigned-byte-p 16 (fq468-kv-scratch-latch-pin 'value-word-seen k outs))))

(defthm fq468-g50-kv-stage-no-read-keeps-the-defined-pair-at-the-cache-ports
  (let ((outs (fq468-outputs envs initst))
        (key (fq468-kv-stage-native-key-view))
        (value (fq468-kv-stage-native-value-view)))
    (implies (fq468-kv-scratch-pair-latch-hold-clock k envs outs)
             (and (equal (fq468-projection-tile-pin 'read-word key (+ 2 k) outs)
                         (fq468-projection-tile-pin 'read-word key k outs))
                  (equal (fq468-projection-tile-pin 'read-word value (+ 2 k) outs)
                         (fq468-projection-tile-pin 'read-word value k outs)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-scratch-disabled-reads-keep-the-pair-latches
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-kv-scratch-pair-latch-hold-clock fq468-kv-scratch-latch-pin
                            fq468-kv-stage-native-key-view fq468-kv-stage-native-value-view
                            fq468-kv-stage-paired-ports-fsm-output-map fq468-kv-scratch-read-latches-fsm-output-map
                            fq468-projection-tile-pin fq468-outputs fq468-clock)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take
                            unsigned-byte-p lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)
