(in-package "SV")

(include-book "kv-write-native-command-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-write-native-mux" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-kv-write-native-command-clock (k envs outs)
  (let ((phase (fq468-kv-write-native-pin 'phase-seen k outs))
        (head (fq468-kv-write-native-pin 'head-seen k outs))
        (word (fq468-kv-write-native-pin 'word-seen k outs)))
    (and (natp k) (<= (+ k 1) (len envs))
         (lhprobe-constraintlist-overridemux-eval
          (fq468-kv-write-data-ports-fsm-constraints) (nthcdr k envs) (nthcdr k outs))
         (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))
         (or (equal phase 2) (equal phase 3))
         (unsigned-byte-p 1 head)
         (unsigned-byte-p 4 word) (< word 9)
         (equal (fq468-kv-write-native-pin 'live-seen k outs) 1)
         (equal (fq468-kv-write-native-pin 'mv-seen k outs) 1)
         (equal (fq468-kv-write-native-pin 'md-seen k outs) 1)
         (equal (fq468-kv-write-native-pin 'mr-seen k outs) 0))))

(defthm fq468-g50-kv-write-sampled-command-selects-its-address-and-offer
  (let* ((outs (fq468-outputs envs initst))
         (phase (fq468-kv-write-native-pin 'phase-seen k outs))
         (head (fq468-kv-write-native-pin 'head-seen k outs))
         (word (fq468-kv-write-native-pin 'word-seen k outs)))
    (implies (fq468-kv-write-native-command-clock k envs outs)
             (and (equal (fq468-kv-write-native-pin 'address k outs) (logapp 2 word head))
                  (equal (fq468-kv-write-native-pin 'write-valid k outs) (if (equal phase 2) 1 0)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-write-command-selects-its-address-without-payload-data
                   (base-cycle k)))
           :in-theory
           (e/d (fq468-kv-write-native-command-clock fq468-kv-write-native-pin
                 fq468-kv-write-data-ports-fsm-output-map fq468-projection-tile-pin fq468-outputs)
                (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                 nth nthcdr take unsigned-byte-p logapp
                 lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                 (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-kv-write-mux-clock-follows-from-the-command-and-defined-payload
  (implies (and (fq468-kv-write-native-command-clock k envs outs)
                (equal (fq468-kv-write-native-pin 'phase-seen k outs) 2)
                (unsigned-byte-p 16 (fq468-kv-write-native-pin 'ke-seen k outs))
                (unsigned-byte-p 16 (fq468-kv-write-native-pin 've-seen k outs))
                (fq468-kv-write-defined-pairs (fq468-kv-write-native-pairs 16 0 k outs)))
           (fq468-kv-write-native-mux-clock k envs outs))
  :hints (("Goal"
           :in-theory (e/d (fq468-kv-write-native-command-clock fq468-kv-write-native-mux-clock)
                           (fq468-kv-write-native-pin fq468-kv-write-native-pairs fq468-kv-write-defined-pairs
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)
