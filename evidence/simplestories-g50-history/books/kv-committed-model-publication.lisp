(in-package "SV")

(include-book "kv-ddr-publication-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-write-to-persisted-owner" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm fq468-kv-write-window-ends-on-a-natural-sample
  (implies (and (natp k) (posp n))
           (natp (+ k (* 2 n))))
  :rule-classes nil))

(local (defthm fq468-kv-ledger-and-persisted-owner-observe-the-same-cache-phase
  (equal (fq468-projection-tile-pin 'state (fq468-kv-write-native-ledger-view) k outs)
         (fq468-kv-persisted-owner-pin 'phase-seen k outs))
  :hints (("Goal"
           :in-theory (e/d (fq468-kv-write-native-ledger-view fq468-kv-persisted-owner-pin
                            fq468-projection-tile-pin fq468-frame-buffer-pin)
                           (lhs-eval-zx lhs-eval-zx-of-cons nth))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-cache-commits-the-owner-of-the-eighteen-modeled-ddr-writes
  (let* ((outs (fq468-outputs envs initst))
         (start (+ 2 begin))
         (sample (+ start (* 2 pairs) (* 2 gap)))
         (pending (+ sample (* 2 clocks)))
         (commit (+ pending (* 2 attention-clocks)))
         (next (+ 2 commit))
         (view (fq468-kv-write-native-ledger-view))
         (prefix-memory (fq468-kv-persisted-owner-pin 'prefix-seen pending outs))
         (prefixes (fq468-successor-kv-pin 'prefixes commit outs))
         (shift (* 12 layer)))
    (implies (and (posp clocks) (natp sample) (natp gap) (natp attention-clocks)
                  (fq468-kv-model-publication-source pairs begin key-source value-source key-gap value-gap envs outs)
                  (fq468-kv-model-publication-window clocks pairs begin gap envs outs)
                  (equal (fq468-projection-tile-pin 'state view sample outs) 2)
                  (equal (fq468-projection-tile-pin 'head view sample outs) 0)
                  (equal (fq468-projection-tile-pin 'word view sample outs) 0)
                  (fq468-kv-write-native-ledger-window clocks sample layer position envs outs)
                  (equal (fq468-projection-tile-pin 'state view pending outs) 4)
                  (fq468-kv-ddr-publication-witness-window
                   clocks pairs start gap witnesses origin memory-clocks 0 envs outs)
                  (<= (+ origin (* 2 memory-clocks)) pending)
                  (fq468-kv-persisted-owner-window attention-clocks pending envs outs)
                  (unsigned-byte-p 72 prefix-memory)
                  (equal (loghead 12 (logtail (* 12 (- 5 layer)) prefix-memory)) position)
                  (fq468-kv-persisted-owner-commit-clock layer position commit envs outs))
             (and (equal (fq468-kv-ddr-publication-words witnesses envs outs)
                         (fq468-kv-guard-addressed-words
                          (fq468-kv-write-model-request-words
                           (fq468-kv-write-reference-history 18 0 layer position) key-source value-source)))
                  (equal (fq468-kv-write-guard-completion-count clocks sample outs) 18)
                  (equal (fq468-successor-kv-pin 'ready commit outs) 1)
                  (equal (fq468-successor-kv-pin 'legal commit outs) 1)
                  (equal (loghead 12 (logtail shift prefixes)) position)
                  (equal (fq468-successor-kv-pin 'prefixes next outs)
                         (logapp shift prefixes (logapp 12 (+ 1 position) (logtail (+ 12 shift) prefixes))))
                  (equal (fq468-successor-kv-pin 'persisted-seen next outs) 0))))
  :hints (("Goal"
           :use (fq468-g50-kv-persisted-row-has-eighteen-actual-modeled-ddr-writes
                 (:instance fq468-kv-write-window-ends-on-a-natural-sample
                   (n clocks) (k (+ 2 begin (* 2 pairs) (* 2 gap))))
                 (:instance fq468-kv-ledger-and-persisted-owner-observe-the-same-cache-phase
                   (k (+ 2 begin (* 2 pairs) (* 2 gap) (* 2 clocks))) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-final-cache-write-establishes-the-persisted-owner
                   (n clocks) (k (+ 2 begin (* 2 pairs) (* 2 gap))))
                 (:instance fq468-g50-cache-commit-publishes-its-persisted-row-on-any-of-the-six-layers
                   (n attention-clocks) (pending (+ 2 begin (* 2 pairs) (* 2 gap) (* 2 clocks)))
                   (prefix-memory
                    (fq468-kv-persisted-owner-pin 'prefix-seen (+ 2 begin (* 2 pairs) (* 2 gap) (* 2 clocks))
                                                  (fq468-outputs envs initst)))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(posp natp acl2::associativity-of-+ acl2::commutativity-of-+
                                        acl2::commutativity-2-of-+))
           :do-not-induct t))
  :rule-classes nil)
