(in-package "SV")

(include-book "kv-authenticated-commit-calendar" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(defund fq468-kv-epoch-replay-cache-start (witness)
  (cdr (assoc-eq :cache-start witness)))

(defund fq468-kv-epoch-replay-check (witness)
  (+ (fq468-kv-authenticated-commit-end (cdr (assoc-eq :cache witness))
                                       (fq468-kv-epoch-replay-cache-start witness))
     (* 2 (cdr (assoc-eq :cache-wait witness)))))

(local (defun fq468-cache-layer-publication-index-induct (offset calendar layer start)
  (if (or (zp offset) (endp calendar))
      (list layer start)
    (fq468-cache-layer-publication-index-induct
     (1- offset) (cdr calendar) (+ 1 layer) (+ 2 start (* 2 (nth 0 (car calendar))))))))

(defthm fq468-consecutive-authenticated-commits-supply-each-layer-publication
  (let ((entry (nth offset calendar))
        (cut (fq468-kv-authenticated-commit-end (take offset calendar) start)))
    (implies (and (natp offset) (< offset (len calendar)) (natp layer)
                  (fq468-kv-authenticated-commit-calendar calendar layer position start envs outs)
                  (fq468-kv-calendar-publishes-modeled-words calendar layer position envs outs))
             (and (fq468-kv-authenticated-commit-clock entry (+ layer offset) position cut envs outs)
                  (fq468-kv-calendar-layer-publishes-modeled-words entry (+ layer offset) position envs outs))))
  :hints (("Goal"
           :induct (fq468-cache-layer-publication-index-induct offset calendar layer start)
           :in-theory (e/d (nth take)
                           ((tau-system) fq468-kv-authenticated-commit-clock fq468-kv-calendar-layer-publishes-modeled-words))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)
