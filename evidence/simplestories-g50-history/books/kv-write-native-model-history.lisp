(in-package "SV")

(include-book "kv-write-native-guard-ledger" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun fq468-kv-write-guard-request-history (n k outs)
  (if (zp n)
      nil
    (let ((rest (fq468-kv-write-guard-request-history (1- n) (+ 2 k) outs)))
      (if (fq468-kv-write-guard-takes-request k outs)
          (cons (append (fq468-kv-write-guard-descriptor k outs)
                        (list (fq468-kv-write-guard-pin 'write-data k outs)))
                rest)
        rest))))

(defun fq468-kv-write-guard-completion-count (n k outs)
  (if (zp n)
      0
    (+ (if (fq468-kv-write-guard-takes-completion k outs) 1 0)
       (fq468-kv-write-guard-completion-count (1- n) (+ 2 k) outs))))

(defun fq468-kv-write-model-request-words (descriptors key-source value-source)
  (if (endp descriptors)
      nil
    (let* ((descriptor (car descriptors))
           (data (fq468-kv-write-reference-data
                  (third descriptor) (fourth descriptor) (fourth key-source) (fourth value-source)
                  (fq468-kv-write-model-exponents key-source)
                  (fq468-kv-write-model-exponents value-source))))
      (cons (append descriptor (list data))
            (fq468-kv-write-model-request-words (cdr descriptors) key-source value-source)))))

(defun fq468-kv-write-native-model-window (clocks n start gap key-source value-source envs outs)
  (if (zp clocks)
      t
    (let ((sample (+ start (* 2 n) (* 2 gap))))
      (and (fq468-kv-write-root-clock sample envs outs)
           (equal (fq468-kv-write-root-pin 'terminal-seen sample outs) 0)
           (implies (fq468-kv-write-guard-takes-request sample outs)
                    (and (fq468-kv-write-model-offer-clock n start gap key-source value-source envs outs)
                         (fq468-kv-write-native-typed-clock sample envs outs)))
           (fq468-kv-write-native-model-window
            (1- clocks) n start (+ 1 gap) key-source value-source envs outs)))))

(local (defthm fq468-kv-write-guard-descriptor-has-the-physical-head-and-word
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-kv-write-native-typed-clock k envs outs)
             (and (equal (third (fq468-kv-write-guard-descriptor k outs))
                         (fq468-kv-write-native-pin 'head-seen k outs))
                  (equal (fourth (fq468-kv-write-guard-descriptor k outs))
                         (fq468-kv-write-native-pin 'word-seen k outs)))))
  :hints (("Goal"
           :use fq468-g50-kv-write-typed-clock-derives-the-integrity-guard-descriptor
           :in-theory (e/d (fq468-kv-write-guard-descriptor)
                           (fq468-outputs fq468-kv-write-native-typed-clock
                            fq468-kv-write-native-pin fq468-kv-write-guard-pin))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-kv-write-guard-acceptance-enables-the-ready-pin
  (implies (fq468-kv-write-guard-takes-request k outs)
           (equal (fq468-kv-write-guard-pin 'write-ready k outs) 1))
  :hints (("Goal" :in-theory (enable fq468-kv-write-guard-takes-request)))
  :rule-classes :forward-chaining))

(defthm fq468-g50-kv-write-guard-history-carries-the-reference-word-at-each-acceptance
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-kv-write-native-ledger-view))
         (sample (+ start (* 2 n) (* 2 gap))))
    (implies (fq468-kv-write-native-model-window clocks n start gap key-source value-source envs outs)
             (and (equal (fq468-kv-write-guard-request-history clocks sample outs)
                         (fq468-kv-write-model-request-words
                          (fq468-kv-write-request-history clocks sample view outs) key-source value-source))
                  (equal (fq468-kv-write-guard-completion-count clocks sample outs)
                         (fq468-kv-write-completion-count clocks sample view outs)))))
  :hints (("Goal"
           :induct (fq468-kv-write-native-model-window
                    clocks n start gap key-source value-source envs (fq468-outputs envs initst))
           :in-theory (disable fq468-outputs fq468-kv-write-native-ledger-view fq468-kv-write-root-clock
                               fq468-kv-write-root-pin fq468-kv-write-native-typed-clock
                               fq468-kv-write-model-offer-clock fq468-kv-write-guard-takes-request
                               fq468-kv-write-guard-takes-completion fq468-kv-write-request-taken
                               fq468-kv-write-completion-taken fq468-kv-write-guard-descriptor
                               fq468-kv-write-guard-pin fq468-kv-write-descriptor
                               fq468-kv-write-reference-data fq468-kv-write-model-exponents)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (fq468-g50-kv-integrity-guard-accepts-the-modeled-typed-record
                 (:instance fq468-g50-kv-write-guard-and-cache-count-the-same-live-transfers
                   (k (+ start (* 2 n) (* 2 gap))))
                 (:instance fq468-kv-write-guard-descriptor-has-the-physical-head-and-word
                   (k (+ start (* 2 n) (* 2 gap)))))))
  :rule-classes nil)

(defthm fq468-g50-kv-persisted-row-has-eighteen-model-words-accepted-by-the-guard
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-kv-write-native-ledger-view))
         (sample (+ start (* 2 n) (* 2 gap))))
    (implies (and (natp clocks) (natp sample)
                  (equal (fq468-projection-tile-pin 'state view sample outs) 2)
                  (equal (fq468-projection-tile-pin 'head view sample outs) 0)
                  (equal (fq468-projection-tile-pin 'word view sample outs) 0)
                  (fq468-kv-write-native-ledger-window clocks sample layer position envs outs)
                  (fq468-kv-write-native-model-window clocks n start gap key-source value-source envs outs)
                  (equal (fq468-projection-tile-pin 'state view (+ sample (* 2 clocks)) outs) 4))
             (and (equal (fq468-kv-write-guard-request-history clocks sample outs)
                         (fq468-kv-write-model-request-words
                          (fq468-kv-write-reference-history 18 0 layer position) key-source value-source))
                  (equal (fq468-kv-write-guard-completion-count clocks sample outs) 18))))
  :hints (("Goal"
           :use (fq468-g50-kv-write-guard-history-carries-the-reference-word-at-each-acceptance
                 (:instance fq468-g50-kv-write-native-persisted-row-retires-all-eighteen-typed-writes
                   (n clocks) (k (+ start (* 2 n) (* 2 gap)))))
           :in-theory (disable fq468-outputs fq468-kv-write-native-ledger-view fq468-projection-tile-pin
                               fq468-kv-write-native-ledger-window fq468-kv-write-native-model-window
                               fq468-kv-write-guard-request-history fq468-kv-write-guard-completion-count
                               fq468-kv-write-model-request-words fq468-kv-write-request-history
                               fq468-kv-write-completion-count fq468-kv-write-reference-history)
           :do-not-induct t))
  :rule-classes nil)
