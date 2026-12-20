(in-package "SV")

(include-book "kv-write-native-shadow-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-write-root-contacts" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-kv-write-shadow-pin (name k outs)
  (fq468-projection-tile-pin name (fq468-kv-write-shadow-ports-fsm-output-map) k outs))

(defund fq468-kv-write-native-typed-clock (k envs outs)
  (let ((layer (fq468-kv-write-shadow-pin 'layer-seen k outs))
        (position (fq468-kv-write-shadow-pin 'position-seen k outs))
        (head (fq468-kv-write-native-pin 'head-seen k outs))
        (word (fq468-kv-write-native-pin 'word-seen k outs)))
    (and (natp k) (<= (+ k 1) (len envs))
         (lhprobe-constraintlist-overridemux-eval
          (fq468-kv-write-shadow-ports-fsm-constraints) (nthcdr k envs) (nthcdr k outs))
         (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))
         (equal (fq468-kv-write-native-pin 'phase-seen k outs) 2)
         (equal (fq468-kv-write-native-pin 'live-seen k outs) 1)
         (unsigned-byte-p 3 layer) (< layer 6)
         (unsigned-byte-p 12 position) (< position 2048)
         (unsigned-byte-p 1 head)
         (unsigned-byte-p 4 word) (< word 9))))

(local (defthm fq468-kv-write-mapper-and-guard-use-the-physical-descriptor
  (and (equal (fq468-kv-write-shadow-pin 'state-seen k outs) (fq468-kv-write-native-pin 'phase-seen k outs))
       (equal (fq468-kv-write-shadow-pin 'live-seen k outs) (fq468-kv-write-native-pin 'live-seen k outs))
       (equal (fq468-kv-write-shadow-pin 'head-seen k outs) (fq468-kv-write-native-pin 'head-seen k outs))
       (equal (fq468-kv-write-shadow-pin 'word-seen k outs) (fq468-kv-write-native-pin 'word-seen k outs))
       (equal (fq468-kv-write-shadow-pin 'request-valid k outs) (fq468-kv-write-native-pin 'write-valid k outs))
       (equal (fq468-kv-write-shadow-pin 'mapper-valid k outs) (fq468-kv-write-native-pin 'mv-seen k outs))
       (equal (fq468-kv-write-shadow-pin 'mapper-direction k outs) (fq468-kv-write-native-pin 'md-seen k outs))
       (equal (fq468-kv-write-shadow-pin 'mapper-reject k outs) (fq468-kv-write-native-pin 'mr-seen k outs))
       (equal (fq468-kv-write-shadow-pin 'request-layer k outs) (fq468-kv-write-guard-pin 'write-layer k outs))
       (equal (fq468-kv-write-shadow-pin 'request-position k outs) (fq468-kv-write-guard-pin 'write-position k outs))
       (equal (fq468-kv-write-shadow-pin 'request-head k outs) (fq468-kv-write-guard-pin 'write-head k outs))
       (equal (fq468-kv-write-shadow-pin 'request-word k outs) (fq468-kv-write-guard-pin 'write-word k outs))
       (equal (fq468-kv-write-shadow-pin 'shadow k outs) (fq468-kv-write-guard-pin 'write-shadow k outs)))
  :hints (("Goal"
           :in-theory (e/d (fq468-kv-write-shadow-pin fq468-kv-write-native-pin fq468-kv-write-guard-pin
                            fq468-projection-tile-pin fq468-kv-write-data-ports-fsm-output-map
                            fq468-kv-write-shadow-ports-fsm-output-map)
                           (lhs-eval-zx lhs-eval-zx-of-cons nth))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-kv-write-typed-clock-derives-the-integrity-guard-descriptor
  (let* ((outs (fq468-outputs envs initst))
         (layer (fq468-kv-write-shadow-pin 'layer-seen k outs))
         (position (fq468-kv-write-shadow-pin 'position-seen k outs))
         (head (fq468-kv-write-native-pin 'head-seen k outs))
         (word (fq468-kv-write-native-pin 'word-seen k outs)))
    (implies (fq468-kv-write-native-typed-clock k envs outs)
             (and (equal (fq468-kv-write-native-pin 'mv-seen k outs) 1)
                  (equal (fq468-kv-write-native-pin 'md-seen k outs) 1)
                  (equal (fq468-kv-write-native-pin 'mr-seen k outs) 0)
                  (equal (fq468-kv-write-native-pin 'write-valid k outs) 1)
                  (equal (fq468-kv-write-guard-pin 'write-layer k outs) layer)
                  (equal (fq468-kv-write-guard-pin 'write-position k outs) position)
                  (equal (fq468-kv-write-guard-pin 'write-head k outs) head)
                  (equal (fq468-kv-write-guard-pin 'write-word k outs) word)
                  (equal (fq468-kv-write-guard-pin 'write-shadow k outs)
                         (fq468-kv-write-shadow-address layer position head word)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-write-mapper-encodes-the-typed-descriptor (base-cycle k))
                 (:instance fq468-kv-write-mapper-and-guard-use-the-physical-descriptor
                   (outs (fq468-outputs envs initst))))
           :in-theory
           (e/d (fq468-kv-write-native-typed-clock fq468-kv-write-shadow-pin
                 fq468-kv-write-shadow-ports-fsm-output-map fq468-projection-tile-pin fq468-outputs)
                (fq468-kv-write-guard-pin fq468-kv-write-native-pin fq468-kv-write-shadow-address
                 fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                 nth nthcdr take unsigned-byte-p lhprobe-constraintlist-overridemux-eval
                 svex-envlists-ovtestsimilar (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)
