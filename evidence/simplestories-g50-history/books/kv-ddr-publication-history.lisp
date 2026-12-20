(in-package "SV")

(include-book "kv-ddr-publication-write" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun fq468-kv-ddr-publication-words (witnesses envs outs)
  (if (endp witnesses)
      nil
    (cons (fq468-kv-ddr-publication-observed-word (car witnesses) envs outs)
          (fq468-kv-ddr-publication-words (cdr witnesses) envs outs))))

(defun fq468-kv-guard-addressed-words (requests)
  (if (endp requests)
      nil
    (cons (cons (fifth (car requests)) (sixth (car requests)))
          (fq468-kv-guard-addressed-words (cdr requests)))))

(defund fq468-kv-ddr-publication-witness-age (witness)
  (cdr (assoc-eq :raw-age witness)))

(defund fq468-kv-ddr-publication-witness-in-memory-window (witness origin memory-clocks next-age)
  (let ((age (fq468-kv-ddr-publication-witness-age witness)))
    (and (natp age) (<= next-age age) (< age memory-clocks)
         (equal (fq468-kv-ddr-publication-raw-sample witness) (+ origin (* 2 age))))))

(defun fq468-kv-ddr-publication-witness-window
    (clocks n start gap witnesses origin memory-clocks next-age envs outs)
  (if (zp clocks)
      (endp witnesses)
    (let* ((capture (+ start (* 2 n) (* 2 gap)))
           (fire (fq468-kv-write-guard-takes-request capture outs)))
      (and (implies fire
                    (and (consp witnesses)
                         (fq468-kv-ddr-publication-transport (car witnesses) capture envs outs)
                         (fq468-kv-ddr-publication-witness-in-memory-window
                          (car witnesses) origin memory-clocks next-age)))
           (fq468-kv-ddr-publication-witness-window
            (1- clocks) n start (+ 1 gap) (if fire (cdr witnesses) witnesses) origin memory-clocks
            (if fire (+ 1 (fq468-kv-ddr-publication-witness-age (car witnesses))) next-age) envs outs)))))

(defthm fq468-g50-kv-ddr-publication-history-follows-accepted-guard-addresses-and-data
  (let* ((outs (fq468-outputs envs initst))
         (capture (+ start (* 2 n) (* 2 gap))))
    (implies (and (natp capture) (natp gap)
                  (fq468-kv-write-native-model-window clocks n start gap key-source value-source envs outs)
                  (fq468-kv-ddr-publication-witness-window
                   clocks n start gap witnesses origin memory-clocks next-age envs outs))
             (equal (fq468-kv-ddr-publication-words witnesses envs outs)
                    (fq468-kv-guard-addressed-words
                     (fq468-kv-write-guard-request-history clocks capture outs)))))
  :hints (("Goal"
           :induct (fq468-kv-ddr-publication-witness-window
                    clocks n start gap witnesses origin memory-clocks next-age envs (fq468-outputs envs initst))
           :in-theory (disable (tau-system) fq468-outputs fq468-kv-ddr-publication-transport
                               fq468-kv-ddr-publication-observed-word fq468-kv-ddr-publication-witness-in-memory-window
                               fq468-kv-ddr-publication-witness-age fq468-kv-write-guard-takes-request
                               fq468-kv-write-root-clock fq468-kv-write-root-pin fq468-kv-write-native-typed-clock
                               fq468-kv-write-model-offer-clock fq468-kv-write-guard-pin)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-g50-guard-accepted-model-word-reaches-the-actual-ddr-write
                   (witness (car witnesses))))
           :in-theory (enable fq468-kv-write-guard-descriptor)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-kv-persisted-row-has-eighteen-actual-modeled-ddr-writes
  (let* ((outs (fq468-outputs envs initst))
         (start (+ 2 begin))
         (sample (+ start (* 2 pairs) (* 2 gap)))
         (view (fq468-kv-write-native-ledger-view)))
    (implies (and (natp clocks) (natp sample) (natp gap)
                  (fq468-kv-model-publication-source pairs begin key-source value-source key-gap value-gap envs outs)
                  (fq468-kv-model-publication-window clocks pairs begin gap envs outs)
                  (equal (fq468-projection-tile-pin 'state view sample outs) 2)
                  (equal (fq468-projection-tile-pin 'head view sample outs) 0)
                  (equal (fq468-projection-tile-pin 'word view sample outs) 0)
                  (fq468-kv-write-native-ledger-window clocks sample layer position envs outs)
                  (equal (fq468-projection-tile-pin 'state view (+ sample (* 2 clocks)) outs) 4)
                  (fq468-kv-ddr-publication-witness-window
                   clocks pairs start gap witnesses origin memory-clocks 0 envs outs))
             (and (equal (fq468-kv-ddr-publication-words witnesses envs outs)
                         (fq468-kv-guard-addressed-words
                          (fq468-kv-write-model-request-words
                           (fq468-kv-write-reference-history 18 0 layer position) key-source value-source)))
                  (equal (fq468-kv-write-guard-completion-count clocks sample outs) 18))))
  :hints (("Goal"
           :use (fq468-g50-cache-writes-use-the-two-staged-model-frames
                 fq468-g50-cache-persisted-row-accepted-all-eighteen-staged-model-words
                 (:instance fq468-g50-kv-ddr-publication-history-follows-accepted-guard-addresses-and-data
                   (n pairs) (start (+ 2 begin)) (next-age 0)))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
