(in-package "SV")

(include-book "kv-write-data-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-tile-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "q-operand-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-kv-write-native-pin (name k outs)
  (fq468-projection-tile-pin name (fq468-kv-write-data-ports-fsm-output-map) k outs))

(defund fq468-kv-write-native-pair (lane k outs)
  (fq468-kv-write-native-pin (fq468-kv-write-lane-symbol "PAIR-SEEN-" lane) k outs))

(defun fq468-kv-write-native-pairs (count lane k outs)
  (if (zp count)
      nil
    (cons (fq468-kv-write-native-pair lane k outs)
          (fq468-kv-write-native-pairs (1- count) (+ 1 lane) k outs))))

(defun fq468-kv-write-defined-pairs (pairs)
  (if (endp pairs)
      t
    (and (unsigned-byte-p 32 (car pairs))
         (fq468-kv-write-defined-pairs (cdr pairs)))))

(local (defthm fq468-kv-write-native-pairs-open-at-a-fixed-count
  (implies (syntaxp (quotep count))
           (equal (fq468-kv-write-native-pairs count lane k outs)
                  (if (zp count)
                      nil
                    (cons (fq468-kv-write-native-pair lane k outs)
                          (fq468-kv-write-native-pairs (1- count) (+ 1 lane) k outs)))))
  :hints (("Goal" :expand ((fq468-kv-write-native-pairs count lane k outs))))))

(local (defthm fq468-kv-write-defined-pairs-open-on-a-cons
  (equal (fq468-kv-write-defined-pairs (cons pair tail))
         (and (unsigned-byte-p 32 pair) (fq468-kv-write-defined-pairs tail)))
  :hints (("Goal" :expand ((fq468-kv-write-defined-pairs (cons pair tail)))))))

(local (defthm fq468-kv-write-empty-pair-list-is-defined
  (fq468-kv-write-defined-pairs nil)
  :hints (("Goal" :expand ((fq468-kv-write-defined-pairs nil))))))

(defund fq468-kv-write-native-mux-clock (k envs outs)
  (let ((head (fq468-kv-write-native-pin 'head-seen k outs))
        (word (fq468-kv-write-native-pin 'word-seen k outs))
        (key-exponents (fq468-kv-write-native-pin 'ke-seen k outs))
        (value-exponents (fq468-kv-write-native-pin 've-seen k outs)))
    (and (natp k) (<= (+ k 1) (len envs))
         (lhprobe-constraintlist-overridemux-eval
          (fq468-kv-write-data-ports-fsm-constraints) (nthcdr k envs) (nthcdr k outs))
         (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))
         (equal (fq468-kv-write-native-pin 'phase-seen k outs) 2)
         (equal (fq468-kv-write-native-pin 'live-seen k outs) 1)
         (equal (fq468-kv-write-native-pin 'mv-seen k outs) 1)
         (equal (fq468-kv-write-native-pin 'md-seen k outs) 1)
         (equal (fq468-kv-write-native-pin 'mr-seen k outs) 0)
         (unsigned-byte-p 1 head)
         (unsigned-byte-p 4 word) (< word 9)
         (unsigned-byte-p 16 key-exponents)
         (unsigned-byte-p 16 value-exponents)
         (fq468-kv-write-defined-pairs (fq468-kv-write-native-pairs 16 0 k outs)))))

(defthm fq468-g50-kv-write-presents-the-sampled-lanes-and-exponents
  (let* ((outs (fq468-outputs envs initst))
         (head (fq468-kv-write-native-pin 'head-seen k outs))
         (word (fq468-kv-write-native-pin 'word-seen k outs))
         (key-exponents (fq468-kv-write-native-pin 'ke-seen k outs))
         (value-exponents (fq468-kv-write-native-pin 've-seen k outs))
         (expected
          (if (< word 8)
              (fq468-kv-write-pack-selected-pairs (fq468-kv-write-native-pairs 16 0 k outs) (<= 4 word))
            (logapp 8 (logtail (* 8 head) key-exponents)
                    (loghead 8 (logtail (* 8 head) value-exponents))))))
    (implies (fq468-kv-write-native-mux-clock k envs outs)
             (and (equal (fq468-kv-write-native-pin 'address k outs) (logapp 2 word head))
                  (equal (fq468-kv-write-native-pin 'write-valid k outs) 1)
                  (equal (fq468-kv-write-native-pin 'write-data k outs) expected))))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-write-mux-packs-sixteen-selected-lanes-or-the-exponents
                   (base-cycle k)))
           :in-theory
           (e/d (fq468-kv-write-native-mux-clock fq468-kv-write-native-pair fq468-kv-write-native-pin
                 fq468-kv-write-data-ports-fsm-output-map fq468-projection-tile-pin fq468-outputs)
                (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                 fq468-kv-write-native-pairs fq468-kv-write-defined-pairs
                 nth nthcdr take unsigned-byte-p fq468-kv-write-pack-selected-pairs loghead logtail logapp
                 lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                 (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)
