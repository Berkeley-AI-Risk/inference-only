(in-package "SV")

(include-book "kv-staged-descriptor-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-write-native-model-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-kv-model-publication-source (pairs begin key-source value-source key-gap value-gap envs outs)
  (let* ((start (+ 2 begin))
         (end (+ start (* 2 pairs)))
         (datapath (fq468-kv-stage-native-datapath-view)))
    (and (natp pairs) (natp start)
         (fq468-kv-staged-descriptor-accept-clock begin envs outs)
         (fq468-kv-native-descriptor-accept-clock begin envs outs)
         (fq468-kv-model-source-writeback 5 key-source envs outs)
         (fq468-kv-model-source-writeback 3 value-source envs outs)
         (fq468-kv-model-descriptor-source-controls key-source 5 key-gap begin envs outs)
         (fq468-kv-model-descriptor-source-controls value-source 3 value-gap begin envs outs)
         (equal (fq468-projection-tile-pin 'pair-pending datapath start outs) 0)
         (equal (fq468-projection-tile-pin 'input-done datapath start outs) 0)
         (equal (fq468-projection-tile-pin 'input-index datapath start outs) 0)
         (fq468-kv-model-pair-read-window pairs start key-source value-source envs outs)
         (equal (fq468-projection-tile-pin 'input-done datapath end outs) 1))))

(defund fq468-kv-model-publication-clock (pairs begin gap envs outs)
  (let* ((start (+ 2 begin))
         (end (+ start (* 2 pairs)))
         (sample (+ end (* 2 gap)))
         (head (fq468-kv-write-native-pin 'head-seen sample outs))
         (word (fq468-kv-write-native-pin 'word-seen sample outs)))
    (and (fq468-kv-write-root-clock sample envs outs)
         (equal (fq468-kv-write-root-pin 'terminal-seen sample outs) 0)
         (implies (fq468-kv-write-guard-takes-request sample outs)
                  (and (natp gap)
                       (fq468-kv-write-native-command-clock sample envs outs)
                       (equal (fq468-kv-write-native-pin 'phase-seen sample outs) 2)
                       (fq468-kv-write-native-typed-clock sample envs outs)
                       (fq468-kv-staged-descriptor-hold-window (+ pairs gap) start envs outs)
                       (equal (fq468-kv-stage-accepted-pairs gap end (fq468-kv-stage-native-writer-view) outs) nil)
                       (fq468-kv-write-model-lane-window 16 0 (fq468-kv-write-data-address head word)
                                                           pairs start gap envs outs))))))

(defun fq468-kv-model-publication-window (clocks pairs begin gap envs outs)
  (if (zp clocks)
      t
    (and (fq468-kv-model-publication-clock pairs begin gap envs outs)
         (fq468-kv-model-publication-window (1- clocks) pairs begin (+ 1 gap) envs outs))))

(local (defthm fq468-kv-stage-and-gap-end-at-the-request-sample
  (equal (+ (+ 2 begin) (* 2 (+ pairs gap)))
         (+ (+ 2 begin) (* 2 pairs) (* 2 gap)))))

(local (defthm fq468-kv-staging-and-writer-clocks-qualify-one-model-offer
  (let* ((outs (fq468-outputs envs initst))
         (start (+ 2 begin))
         (sample (+ start (* 2 pairs) (* 2 gap))))
    (implies (and (fq468-kv-model-publication-source pairs begin key-source value-source key-gap value-gap envs outs)
                  (fq468-kv-model-publication-clock pairs begin gap envs outs)
                  (fq468-kv-write-guard-takes-request sample outs))
             (and (fq468-kv-write-native-typed-clock sample envs outs)
                  (fq468-kv-write-model-offer-clock pairs start gap key-source value-source envs outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-cache-write-descriptor-uses-the-staged-model-exponents
                   (k begin) (clocks (+ pairs gap)))
                 (:instance fq468-kv-model-pair-reads-follow-the-two-written-frames
                   (k (+ 2 begin)) (n pairs) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-kv-model-publication-source fq468-kv-model-publication-clock
                            fq468-kv-write-model-offer-clock fq468-kv-write-stage-source-window
                            fq468-kv-write-model-exponents)
                           ((tau-system) fq468-outputs fq468-kv-model-pair-read-window
                            fq468-kv-stage-native-retained-pair-window fq468-kv-staged-descriptor-hold-window
                            fq468-kv-staged-descriptor-accept-clock fq468-kv-native-descriptor-accept-clock
                            fq468-kv-model-source-writeback fq468-kv-model-descriptor-source-controls
                            fq468-kv-stage-accepted-pairs fq468-kv-write-native-pin fq468-kv-write-root-pin
                            fq468-kv-write-root-clock fq468-kv-write-guard-takes-request
                            fq468-kv-write-native-command-clock fq468-kv-write-native-typed-clock
                            fq468-kv-write-model-lane-window fq468-projection-tile-pin loghead logapp))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-cache-writes-use-the-two-staged-model-frames
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-kv-model-publication-source pairs begin key-source value-source key-gap value-gap envs outs)
                  (fq468-kv-model-publication-window clocks pairs begin gap envs outs))
             (fq468-kv-write-native-model-window clocks pairs (+ 2 begin) gap key-source value-source envs outs)))
  :hints (("Goal"
           :induct (fq468-kv-model-publication-window clocks pairs begin gap envs (fq468-outputs envs initst))
           :in-theory (e/d (fq468-kv-model-publication-clock)
                           ((tau-system) fq468-outputs fq468-kv-model-publication-source
                            fq468-kv-write-root-clock fq468-kv-write-root-pin fq468-kv-write-guard-takes-request
                            fq468-kv-write-native-typed-clock fq468-kv-write-model-offer-clock
                            fq468-kv-write-native-pin fq468-kv-write-native-command-clock
                            fq468-kv-staged-descriptor-hold-window fq468-kv-stage-accepted-pairs
                            fq468-kv-write-model-lane-window))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use fq468-kv-staging-and-writer-clocks-qualify-one-model-offer
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-cache-persisted-row-accepted-all-eighteen-staged-model-words
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-kv-write-native-ledger-view))
         (sample (+ (+ 2 begin) (* 2 pairs) (* 2 gap))))
    (implies (and (natp clocks) (natp sample)
                  (fq468-kv-model-publication-source pairs begin key-source value-source key-gap value-gap envs outs)
                  (fq468-kv-model-publication-window clocks pairs begin gap envs outs)
                  (equal (fq468-projection-tile-pin 'state view sample outs) 2)
                  (equal (fq468-projection-tile-pin 'head view sample outs) 0)
                  (equal (fq468-projection-tile-pin 'word view sample outs) 0)
                  (fq468-kv-write-native-ledger-window clocks sample layer position envs outs)
                  (equal (fq468-projection-tile-pin 'state view (+ sample (* 2 clocks)) outs) 4))
             (and (equal (fq468-kv-write-guard-request-history clocks sample outs)
                         (fq468-kv-write-model-request-words
                          (fq468-kv-write-reference-history 18 0 layer position) key-source value-source))
                  (equal (fq468-kv-write-guard-completion-count clocks sample outs) 18))))
  :hints (("Goal"
           :use (fq468-g50-cache-writes-use-the-two-staged-model-frames
                 (:instance fq468-g50-kv-persisted-row-has-eighteen-model-words-accepted-by-the-guard
                   (n pairs) (start (+ 2 begin))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
