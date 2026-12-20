(in-package "SV")

(include-book "kv-authenticated-layer-commit" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-kv-authenticated-commit-clock (entry layer position k envs outs)
  (b* (((acl2::nths commit-gap begin pairs gap clocks attention-clocks key-source value-source
             key-gap value-gap witnesses origin memory-clocks) entry)
       (start (+ 2 begin))
       (sample (+ start (* 2 pairs) (* 2 gap)))
       (pending (+ sample (* 2 clocks)))
       (commit (+ pending (* 2 attention-clocks)))
       (view (fq468-kv-write-native-ledger-view))
       (prefix-memory (fq468-kv-persisted-owner-pin 'prefix-seen pending outs)))
    (and (equal commit (+ k (* 2 commit-gap)))
         (fq468-kv-layer-commit-with-gap commit-gap layer position k envs outs)
         (posp clocks) (natp sample) (natp gap) (natp attention-clocks) (<= k begin)
         (fq468-kv-model-publication-source pairs begin key-source value-source key-gap value-gap envs outs)
         (fq468-kv-model-publication-window clocks pairs begin gap envs outs)
         (equal (fq468-projection-tile-pin 'state view sample outs) 2)
         (equal (fq468-projection-tile-pin 'head view sample outs) 0)
         (equal (fq468-projection-tile-pin 'word view sample outs) 0)
         (fq468-kv-write-native-ledger-window clocks sample layer position envs outs)
         (equal (fq468-projection-tile-pin 'state view pending outs) 4)
         (fq468-kv-ddr-publication-witness-window clocks pairs start gap witnesses origin memory-clocks 0 envs outs)
         (<= (+ origin (* 2 memory-clocks)) pending)
         (fq468-kv-persisted-owner-window attention-clocks pending envs outs)
         (unsigned-byte-p 72 prefix-memory)
         (equal (loghead 12 (logtail (* 12 (- 5 layer)) prefix-memory)) position)
         (fq468-kv-persisted-owner-commit-clock layer position commit envs outs))))

(defund fq468-kv-calendar-layer-publishes-modeled-words (entry layer position envs outs)
  (b* (((acl2::nths & & & & & & key-source value-source & & witnesses & &) entry))
    (equal (fq468-kv-ddr-publication-words witnesses envs outs)
           (fq468-kv-guard-addressed-words
            (fq468-kv-write-model-request-words
             (fq468-kv-write-reference-history 18 0 layer position) key-source value-source)))))

(local (defthm fq468-g50-calendar-entry-publishes-its-model-words-and-advances-the-prefix
  (let ((outs (fq468-outputs envs initst))
        (after (+ 2 k (* 2 (nth 0 entry)))))
    (implies (and (natp k) (unsigned-byte-p 3 layer) (< layer 6) (unsigned-byte-p 11 position)
                  (equal (fq468-successor-kv-pin 'prefixes k outs)
                         (fq468-kv-layer-prefix-word 6 layer position))
                  (fq468-kv-authenticated-commit-clock entry layer position k envs outs))
             (and (natp after)
                  (fq468-kv-calendar-layer-publishes-modeled-words entry layer position envs outs)
                  (equal (fq468-successor-kv-pin 'prefixes after outs)
                         (fq468-kv-layer-prefix-word 6 (+ 1 layer) position)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-owned-layer-prefix-advance-publishes-its-eighteen-modeled-ddr-writes
                   (commit-gap (nth 0 entry)) (begin (nth 1 entry)) (pairs (nth 2 entry))
                   (gap (nth 3 entry)) (clocks (nth 4 entry)) (attention-clocks (nth 5 entry))
                   (key-source (nth 6 entry)) (value-source (nth 7 entry))
                   (key-gap (nth 8 entry)) (value-gap (nth 9 entry))
                   (witnesses (nth 10 entry)) (origin (nth 11 entry)) (memory-clocks (nth 12 entry)))
                 (:instance fq468-g50-one-owned-layer-commit-advances-the-visible-prefix-model (gap (nth 0 entry))))
           :in-theory (union-theories (theory 'minimal-theory)
                                       '(fq468-kv-authenticated-commit-clock fq468-kv-calendar-layer-publishes-modeled-words
                                         acl2::associativity-of-+ acl2::commutativity-of-+ acl2::commutativity-2-of-+))
           :do-not-induct t))
  :rule-classes nil))

(defun fq468-kv-authenticated-commit-calendar (calendar layer position k envs outs)
  (if (endp calendar)
      t
    (and (fq468-kv-authenticated-commit-clock (car calendar) layer position k envs outs)
         (fq468-kv-authenticated-commit-calendar
          (cdr calendar) (1+ layer) position (+ 2 k (* 2 (nth 0 (car calendar)))) envs outs))))

(defun fq468-kv-authenticated-commit-end (calendar k)
  (if (endp calendar)
      k
    (fq468-kv-authenticated-commit-end (cdr calendar) (+ 2 k (* 2 (nth 0 (car calendar)))))))

(defun fq468-kv-calendar-publishes-modeled-words (calendar layer position envs outs)
  (if (endp calendar)
      t
    (and (fq468-kv-calendar-layer-publishes-modeled-words (car calendar) layer position envs outs)
         (fq468-kv-calendar-publishes-modeled-words (cdr calendar) (1+ layer) position envs outs))))

(defthm fq468-g50-authenticated-commit-calendar-publishes-each-owned-layer-and-counts-the-prefix
  (let* ((outs (fq468-outputs envs initst))
         (after (fq468-kv-authenticated-commit-end calendar k))
         (count (+ layer (len calendar))))
    (implies (and (natp k) (unsigned-byte-p 3 layer) (<= count 6) (unsigned-byte-p 11 position)
                  (equal (fq468-successor-kv-pin 'prefixes k outs)
                         (fq468-kv-layer-prefix-word 6 layer position))
                  (fq468-kv-authenticated-commit-calendar calendar layer position k envs outs))
             (and (fq468-kv-calendar-publishes-modeled-words calendar layer position envs outs)
                  (equal (fq468-successor-kv-pin 'prefixes after outs)
                         (fq468-kv-layer-prefix-word 6 count position)))))
  :hints (("Goal"
           :induct (fq468-kv-authenticated-commit-calendar calendar layer position k envs (fq468-outputs envs initst))
           :in-theory (e/d (unsigned-byte-p acl2::integer-range-p)
                           ((tau-system) fq468-outputs fq468-kv-authenticated-commit-clock
                            fq468-kv-calendar-layer-publishes-modeled-words
                            fq468-successor-kv-pin fq468-kv-layer-prefix-word (:e fq468-kv-layer-prefix-word)))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-g50-calendar-entry-publishes-its-model-words-and-advances-the-prefix
                   (entry (car calendar))))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-six-authenticated-cache-commits-publish-model-words-and-advance-all-prefixes
  (let* ((outs (fq468-outputs envs initst))
         (before (fq468-successor-kv-pin 'prefixes k outs))
         (after (fq468-kv-authenticated-commit-end calendar k)))
    (implies (and (natp k) (unsigned-byte-p 11 position) (unsigned-byte-p 72 before)
                  (equal (len calendar) 6) (fq468-terminal-prefixes-match 6 before position)
                  (fq468-kv-authenticated-commit-calendar calendar 0 position k envs outs))
             (and (fq468-kv-calendar-publishes-modeled-words calendar 0 position envs outs)
                  (fq468-terminal-prefixes-match 6 (fq468-successor-kv-pin 'prefixes after outs) (+ 1 position)))))
  :hints (("Goal"
           :use ((:instance fq468-model-cache-prefix-word-starts-from-six-matching-prefixes
                   (prefixes (fq468-successor-kv-pin 'prefixes k (fq468-outputs envs initst))))
                 (:instance fq468-g50-authenticated-commit-calendar-publishes-each-owned-layer-and-counts-the-prefix
                   (layer 0))
                 fq468-model-cache-prefix-word-is-complete-after-all-six-layers)
           :in-theory (disable (tau-system) fq468-outputs fq468-terminal-prefixes-match (:e fq468-terminal-prefixes-match)
                               fq468-kv-authenticated-commit-calendar fq468-kv-authenticated-commit-end
                               fq468-kv-calendar-publishes-modeled-words fq468-successor-kv-pin
                               fq468-kv-layer-prefix-word (:e fq468-kv-layer-prefix-word) unsigned-byte-p)
           :do-not-induct t))
  :rule-classes nil)
