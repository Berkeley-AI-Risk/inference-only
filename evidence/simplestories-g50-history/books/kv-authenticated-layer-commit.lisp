(in-package "SV")

(include-book "kv-layer-commit-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-committed-model-publication" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthm fq468-g50-owned-layer-prefix-advance-publishes-its-eighteen-modeled-ddr-writes
  (let* ((outs (fq468-outputs envs initst))
         (start (+ 2 begin))
         (sample (+ start (* 2 pairs) (* 2 gap)))
         (pending (+ sample (* 2 clocks)))
         (commit (+ pending (* 2 attention-clocks)))
         (next (+ 2 commit))
         (view (fq468-kv-write-native-ledger-view))
         (prefix-memory (fq468-kv-persisted-owner-pin 'prefix-seen pending outs)))
    (implies (and (natp k) (unsigned-byte-p 3 layer) (< layer 6) (unsigned-byte-p 11 position)
                  (equal commit (+ k (* 2 commit-gap)))
                  (equal (fq468-successor-kv-pin 'prefixes k outs)
                         (fq468-kv-layer-prefix-word 6 layer position))
                  (fq468-kv-layer-commit-with-gap commit-gap layer position k envs outs)
                  (posp clocks) (natp sample) (natp gap) (natp attention-clocks)
                  (<= k begin)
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
                  (equal (fq468-successor-kv-pin 'prefixes next outs)
                         (fq468-kv-layer-prefix-word 6 (+ 1 layer) position))
                  (equal (fq468-successor-kv-pin 'persisted-seen next outs) 0))))
  :hints (("Goal"
           :use (fq468-g50-cache-commits-the-owner-of-the-eighteen-modeled-ddr-writes
                 (:instance fq468-g50-one-owned-layer-commit-advances-the-visible-prefix-model (gap commit-gap)))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(acl2::associativity-of-+ acl2::commutativity-of-+ acl2::commutativity-2-of-+))
           :do-not-induct t))
  :rule-classes nil)
