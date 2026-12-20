(in-package "SV")

(include-book "kv-reference-epoch-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "simple-stories-reference-cache-prefix" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(local
 (defun fq468-epoch-history-listsp (histories)
   (if (endp histories)
       (equal histories nil)
     (and (true-listp (car histories))
          (fq468-epoch-history-listsp (cdr histories))))))

(local
 (defthm fq468-reference-position-produces-proper-histories
   (fq468-epoch-history-listsp
    (cdr (fq468-simple-stories-reference-position n layer token position hidden histories image)))
   :hints (("Goal"
            :induct (fq468-simple-stories-reference-position n layer token position hidden histories image)
            :in-theory (disable (tau-system) fq468-simple-stories-reference-cache-frames
                                fq468-simple-stories-reference-query fq468-attention-reference-cache-history-output
                                fq468-layer-reference-after-attention)
            :do-not '(generalize eliminate-destructors)))))

(local
 (defthm fq468-reference-tape-preserves-proper-histories
   (implies (fq468-epoch-history-listsp histories)
            (fq468-epoch-history-listsp
             (cdr (fq468-simple-stories-reference-tape tokens position histories image))))
   :hints (("Goal"
            :induct (fq468-simple-stories-reference-tape tokens position histories image)
            :in-theory (disable (tau-system) fq468-simple-stories-reference-position
                                fq468-simple-stories-reference-greedy acl2::ssv-embedding)
            :do-not '(generalize eliminate-destructors)))))

(local
 (defthm fq468-proper-epoch-history-at-layer
   (implies (fq468-epoch-history-listsp histories)
            (true-listp (nth layer histories)))
   :hints (("Goal" :induct (nth layer histories)
            :in-theory (enable nth)
            :do-not '(generalize eliminate-destructors)))))

(local
 (defun fq468-epoch-layer-length-induct (layer count histories)
   (if (or (zp layer) (zp count))
       histories
     (fq468-epoch-layer-length-induct (1- layer) (1- count) (cdr histories)))))

(local
 (defthm fq468-complete-epoch-history-layer-length
   (implies (and (natp layer) (natp count) (< layer count)
                 (fq468-simple-stories-cache-histories-end-at-position count position histories))
            (equal (len (nth layer histories)) position))
   :hints (("Goal"
            :induct (fq468-epoch-layer-length-induct layer count histories)
            :in-theory (enable fq468-simple-stories-cache-histories-end-at-position nth)
            :do-not '(generalize eliminate-destructors)))
   :rule-classes nil))

(defthm fq468-reference-epoch-uses-the-entire-layer-history
  (let ((history (nth layer (cdr (fq468-simple-stories-reference-tape tokens 0 nil image)))))
    (implies (and (natp layer) (< layer 6))
             (equal (take (len tokens) history) history)))
  :hints (("Goal"
           :use ((:instance fq468-simple-stories-reference-cache-prefix-starts-at-zero-after-reset-or-clear)
                 (:instance fq468-complete-epoch-history-layer-length
                   (count 6) (position (len tokens))
                   (histories (cdr (fq468-simple-stories-reference-tape tokens 0 nil image)))))
           :in-theory (e/d (acl2::take-of-len-free acl2::list-fix-when-true-listp)
                           ((tau-system) fq468-simple-stories-reference-tape
                            fq468-simple-stories-cache-histories-end-at-position nth len take))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-reference-epoch-layer-history-is-modeled-by-its-published-stages
  (implies (and (natp layer) (< layer 6)
                (fq468-kv-chronological-stage-publications tokens witnesses stages nil layer image envs outs))
           (fq468-attention-modeled-epoch-stages
            witnesses (nth layer (cdr (fq468-simple-stories-reference-tape tokens 0 nil image)))
            stages layer envs outs))
  :hints (("Goal"
           :use (fq468-reference-epoch-uses-the-entire-layer-history
                 fq468-reference-epoch-builds-its-published-cache-history-from-empty)
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
