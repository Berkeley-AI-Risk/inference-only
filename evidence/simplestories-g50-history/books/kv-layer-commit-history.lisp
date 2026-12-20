(in-package "SV")

(include-book "kv-layer-prefix-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-visible-prefix-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-layer-five-kv-commit" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-kv-layer-owned-commit-clock (layer position k envs outs)
  (if (equal layer 5)
      (and (fq468-terminal-layer-five-kv-acceptance-clock position k envs outs)
           (fq468-terminal-layer-five-datapath-commit-clock position k envs outs))
    (and (fq468-successor-kv-acceptance-clock layer position k envs outs)
         (fq468-successor-datapath-commit-clock layer position k envs outs))))

(defund fq468-kv-layer-commit-with-gap (gap layer position k envs outs)
  (let ((commit (+ k (* 2 gap))))
    (and (natp gap)
         (fq468-kv-visible-prefix-clock k envs outs)
         (fq468-kv-noncommit-prefix-window gap k envs outs)
         (fq468-kv-visible-prefix-clock commit envs outs)
         (fq468-kv-layer-owned-commit-clock layer position commit envs outs))))

(defthm fq468-g50-one-owned-layer-commit-advances-the-visible-prefix-model
  (let* ((outs (fq468-outputs envs initst))
         (commit (+ k (* 2 gap))))
    (implies (and (natp k) (unsigned-byte-p 3 layer) (< layer 6) (unsigned-byte-p 11 position)
                  (equal (fq468-successor-kv-pin 'prefixes k outs)
                         (fq468-kv-layer-prefix-word 6 layer position))
                  (fq468-kv-layer-commit-with-gap gap layer position k envs outs))
             (and (natp (+ 2 commit))
                  (equal (fq468-successor-kv-pin 'prefixes (+ 2 commit) outs)
                         (fq468-kv-layer-prefix-word 6 (+ 1 layer) position)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-visible-cache-prefixes-persist-between-qualified-noncommit-samples
                   (n gap))
                 (:instance fq468-g50-successor-commit-publishes-the-physical-prefix-and-retires-the-stage
                   (k (+ k (* 2 gap))))
                 (:instance fq468-g50-terminal-commit-publishes-the-layer-five-prefix-and-clears-the-owner
                   (k (+ k (* 2 gap))))
                 fq468-model-cache-prefix-word-advances-at-the-current-layer)
           :in-theory (e/d (fq468-kv-layer-commit-with-gap fq468-kv-layer-owned-commit-clock)
                           ((tau-system) fq468-outputs fq468-kv-visible-prefix-clock
                            fq468-kv-noncommit-prefix-window fq468-successor-kv-pin
                            fq468-kv-layer-prefix-word (:e fq468-kv-layer-prefix-word)
                            fq468-successor-kv-acceptance-clock fq468-successor-datapath-commit-clock
                            fq468-terminal-layer-five-kv-acceptance-clock fq468-terminal-layer-five-datapath-commit-clock
                            unsigned-byte-p loghead logtail logapp))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-kv-layer-commit-history (gaps layer position k envs outs)
  (if (endp gaps)
      t
    (and (fq468-kv-layer-commit-with-gap (car gaps) layer position k envs outs)
         (fq468-kv-layer-commit-history
          (cdr gaps) (+ 1 layer) position (+ 2 k (* 2 (car gaps))) envs outs))))

(defun fq468-kv-layer-commit-history-end (gaps k)
  (if (endp gaps)
      k
    (fq468-kv-layer-commit-history-end (cdr gaps) (+ 2 k (* 2 (car gaps))))))

(defthm fq468-g50-ordered-layer-commits-implement-the-prefix-model-on-one-cache-history
  (let* ((outs (fq468-outputs envs initst))
         (after (fq468-kv-layer-commit-history-end gaps k))
         (count (+ layer (len gaps))))
    (implies (and (natp k) (unsigned-byte-p 3 layer) (<= count 6) (unsigned-byte-p 11 position)
                  (equal (fq468-successor-kv-pin 'prefixes k outs)
                         (fq468-kv-layer-prefix-word 6 layer position))
                  (fq468-kv-layer-commit-history gaps layer position k envs outs))
             (equal (fq468-successor-kv-pin 'prefixes after outs)
                    (fq468-kv-layer-prefix-word 6 count position))))
  :hints (("Goal"
           :induct (fq468-kv-layer-commit-history gaps layer position k envs (fq468-outputs envs initst))
           :in-theory (e/d (unsigned-byte-p acl2::integer-range-p)
                           ((tau-system) fq468-outputs fq468-kv-layer-commit-with-gap
                            fq468-successor-kv-pin fq468-kv-layer-prefix-word (:e fq468-kv-layer-prefix-word)))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-g50-one-owned-layer-commit-advances-the-visible-prefix-model (gap (car gaps))))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-six-ordered-cache-commits-advance-every-physical-prefix-to-the-next-position
  (let* ((outs (fq468-outputs envs initst))
         (before (fq468-successor-kv-pin 'prefixes k outs))
         (after (fq468-kv-layer-commit-history-end gaps k)))
    (implies (and (natp k) (unsigned-byte-p 11 position) (unsigned-byte-p 72 before)
                  (equal (len gaps) 6) (fq468-terminal-prefixes-match 6 before position)
                  (fq468-kv-layer-commit-history gaps 0 position k envs outs))
             (fq468-terminal-prefixes-match 6 (fq468-successor-kv-pin 'prefixes after outs) (+ 1 position))))
  :hints (("Goal"
           :use ((:instance fq468-model-cache-prefix-word-starts-from-six-matching-prefixes
                   (prefixes (fq468-successor-kv-pin 'prefixes k (fq468-outputs envs initst))))
                 (:instance fq468-g50-ordered-layer-commits-implement-the-prefix-model-on-one-cache-history
                   (layer 0))
                 fq468-model-cache-prefix-word-is-complete-after-all-six-layers)
           :in-theory (disable (tau-system) fq468-outputs fq468-terminal-prefixes-match
                               (:e fq468-terminal-prefixes-match) fq468-kv-layer-commit-history
                               fq468-kv-layer-commit-history-end fq468-successor-kv-pin fq468-kv-layer-prefix-word
                               (:e fq468-kv-layer-prefix-word) unsigned-byte-p)
           :do-not-induct t))
  :rule-classes nil)
