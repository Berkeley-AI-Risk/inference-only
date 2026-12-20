(in-package "SV")

(include-book "kv-epoch-publication-calendar" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-authenticated-commit-to-shell" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "shell-tape-visible-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(defund fq468-kv-epoch-position-publication-window (witness position epoch frontier envs outs)
  (let* ((cache (cdr (assoc-eq :cache witness)))
         (wait (cdr (assoc-eq :cache-wait witness)))
         (clocks (cdr (assoc-eq :epoch-clocks witness)))
         (start (fq468-kv-epoch-replay-cache-start witness))
         (check (fq468-kv-epoch-replay-check witness)))
    (and (natp frontier) (<= frontier start) (<= start check)
         (fq468-kv-authenticated-terminal-shell-window cache position start wait envs outs)
         (natp epoch) (natp clocks) (equal check (+ epoch (* 2 clocks)))
         (equal (fq468-tape-pin 'count-seen epoch outs) 0)
         (fq468-shell-live-tape-window (+ 1 clocks) epoch envs outs))))

(defun fq468-kv-epoch-position-publication-history (witnesses position epoch frontier envs outs)
  (if (endp witnesses)
      t
    (and (fq468-kv-epoch-position-publication-window (car witnesses) position epoch frontier envs outs)
         (fq468-kv-epoch-position-publication-history
          (cdr witnesses) (+ 1 position) epoch (+ 2 (fq468-kv-epoch-replay-check (car witnesses)))
          envs outs))))

(local
 (defun fq468-kv-epoch-position-publication-induct (slot witnesses position frontier)
   (if (or (zp slot) (endp witnesses))
       (list position frontier)
     (fq468-kv-epoch-position-publication-induct
      (1- slot) (cdr witnesses) (+ 1 position) (+ 2 (fq468-kv-epoch-replay-check (car witnesses)))))))

(defthm fq468-g50-indexed-epoch-publication-selects-the-actual-position-commit-window
  (let* ((witness (nth slot witnesses))
         (cache (cdr (assoc-eq :cache witness)))
         (start (fq468-kv-epoch-replay-cache-start witness)))
    (implies (and (natp base) (natp slot) (< slot (len witnesses))
                  (fq468-kv-epoch-position-publication-history witnesses base epoch frontier envs outs))
             (fq468-kv-authenticated-terminal-shell-window
              cache (+ base slot) start (cdr (assoc-eq :cache-wait witness)) envs outs)))
  :hints (("Goal"
           :induct (fq468-kv-epoch-position-publication-induct slot witnesses base frontier)
           :in-theory (e/d (nth fq468-kv-epoch-position-publication-window)
                           ((tau-system) fq468-kv-authenticated-terminal-shell-window
                            fq468-kv-epoch-replay-cache-start fq468-kv-epoch-replay-check
                            fq468-shell-live-tape-window))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

(defthm fq468-g50-indexed-epoch-publication-commits-before-replay-or-final-rms
  (let* ((outs (fq468-outputs envs initst))
         (witness (nth slot witnesses))
         (cache (cdr (assoc-eq :cache witness)))
         (position (+ base slot))
         (check (fq468-kv-epoch-replay-check witness))
         (tape (fq468-terminal-layer-five-shell-pin 'tape-seen check outs)))
    (implies (and (natp base) (natp slot) (< slot (len witnesses))
                  (fq468-kv-epoch-position-publication-history witnesses base epoch frontier envs outs))
             (and (fq468-kv-calendar-publishes-modeled-words cache 0 position envs outs)
                  (equal (fq468-terminal-layer-five-shell-pin 'committed-seen (+ 2 check) outs) (+ 1 position))
                  (equal (fq468-terminal-layer-five-shell-pin 'fail-seen (+ 2 check) outs) 0)
                  (equal (fq468-terminal-layer-five-shell-pin 'phase-seen (+ 2 check) outs)
                         (if (< (+ 1 position) tape) 1 11)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-indexed-epoch-publication-selects-the-actual-position-commit-window
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-six-modeled-cache-commits-supply-the-actual-shell-prefix-check
                   (position (+ base slot))
                   (calendar (cdr (assoc-eq :cache (nth slot witnesses))))
                   (k (fq468-kv-epoch-replay-cache-start (nth slot witnesses)))
                   (wait (cdr (assoc-eq :cache-wait (nth slot witnesses))))))
           :in-theory (union-theories (theory 'minimal-theory)
                         '(fq468-kv-authenticated-terminal-shell-window fq468-kv-epoch-replay-check))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-indexed-epoch-position-supplies-its-authenticated-layer-publication
  (let* ((outs (fq468-outputs envs initst))
         (witness (nth slot witnesses))
         (position (+ base slot))
         (cache (cdr (assoc-eq :cache witness)))
         (start (fq468-kv-epoch-replay-cache-start witness))
         (entry (nth layer cache))
         (cut (fq468-kv-authenticated-commit-end (take layer cache) start)))
    (implies (and (natp base) (natp slot) (< slot (len witnesses))
                  (natp layer) (< layer 6)
                  (fq468-kv-epoch-position-publication-history witnesses base epoch frontier envs outs))
             (and (fq468-kv-authenticated-commit-clock entry layer position cut envs outs)
                  (fq468-kv-calendar-layer-publishes-modeled-words entry layer position envs outs)
                  (fq468-kv-model-publication-source
                   (nth 2 entry) (nth 1 entry) (nth 6 entry) (nth 7 entry) (nth 8 entry) (nth 9 entry) envs outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-indexed-epoch-publication-selects-the-actual-position-commit-window
                   (outs (fq468-outputs envs initst)))
                 fq468-g50-indexed-epoch-publication-commits-before-replay-or-final-rms
                 (:instance fq468-consecutive-authenticated-commits-supply-each-layer-publication
                   (calendar (cdr (assoc-eq :cache (nth slot witnesses))))
                   (start (fq468-kv-epoch-replay-cache-start (nth slot witnesses)))
                   (offset layer) (layer 0) (position (+ base slot))
                   (outs (fq468-outputs envs initst))))
           :in-theory (union-theories (theory 'minimal-theory)
                        '(fq468-kv-authenticated-terminal-shell-window fq468-kv-authenticated-commit-clock
                          acl2::commutativity-of-+ acl2::unicity-of-0 (:definition fix) natp))
           :do-not-induct t))
  :rule-classes nil)
