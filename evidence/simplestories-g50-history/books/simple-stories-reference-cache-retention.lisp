(in-package "SV")

(include-book "simple-stories-reference-tape" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(local (defun fq468-cache-retention-layer-induct (layer n before after)
  (if (zp layer)
      (list n before after)
    (fq468-cache-retention-layer-induct (1- layer) (1- n) (cdr before) (cdr after)))))

(local (defthm fq468-an-existing-row-is-unchanged-by-a-prefix-extension
  (implies (and (natp row) (< row (len prior))
                (equal (take (len prior) extended) (list-fix prior)))
           (equal (nth row extended) (nth row prior)))
  :hints (("Goal"
           :use ((:instance acl2::nth-of-take (i row) (n (len prior)) (l extended))
                 (:instance acl2::nth-of-list-fix (n row) (x prior)))
           :in-theory (disable (tau-system) nth take list-fix)
           :do-not '(generalize eliminate-destructors)
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-one-position-extension-retains-an-existing-layer-cache-row
  (let ((prior (nth layer before)) (extended (nth layer after)))
    (implies (and (natp layer) (natp n) (< layer n)
                  (natp row) (< row (len prior))
                  (fq468-simple-stories-cache-histories-extend-one-position n before after))
             (and (< row (len extended)) (equal (nth row extended) (nth row prior)))))
  :hints (("Goal" :induct (fq468-cache-retention-layer-induct layer n before after)
           :do-not '(generalize eliminate-destructors)
           :in-theory (disable (tau-system) take list-fix))
          ("Subgoal *1/1"
           :use ((:instance fq468-an-existing-row-is-unchanged-by-a-prefix-extension
                   (prior (car before)) (extended (car after))))
           :expand ((nth layer before) (nth layer after)
                    (fq468-simple-stories-cache-histories-extend-one-position n before after))
           :do-not-induct t)
          ("Subgoal *1/2"
           :expand ((nth layer before) (nth layer after))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-simple-stories-reference-position-retains-an-existing-layer-cache-row
  (let* ((before (nth cache-layer histories))
         (after (nth cache-layer (cdr (fq468-simple-stories-reference-position
                                       n layer token position hidden histories image)))))
    (implies (and (natp cache-layer) (natp n) (< cache-layer n) (natp row) (< row (len before)))
             (and (< row (len after)) (equal (nth row after) (nth row before)))))
  :hints (("Goal"
           :use (fq468-simple-stories-reference-position-preserves-every-earlier-cache-entry
                 (:instance fq468-one-position-extension-retains-an-existing-layer-cache-row
                   (layer cache-layer) (before histories)
                   (after (cdr (fq468-simple-stories-reference-position n layer token position hidden histories image)))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-simple-stories-reference-tape-retains-an-existing-layer-cache-row
  (let* ((before (nth layer histories))
         (after (nth layer (cdr (fq468-simple-stories-reference-tape tokens position histories image)))))
    (implies (and (natp layer) (< layer 6) (natp row) (< row (len before)))
             (and (< row (len after)) (equal (nth row after) (nth row before)))))
  :hints (("Goal"
           :induct (fq468-simple-stories-reference-tape tokens position histories image)
           :in-theory (disable (tau-system) fq468-simple-stories-reference-position
                               fq468-simple-stories-reference-greedy acl2::ssv-embedding nth)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-simple-stories-reference-position-retains-an-existing-layer-cache-row
                   (n 6) (layer 0) (cache-layer layer) (token (car tokens))
                   (hidden (acl2::ssv-embedding (car tokens) image))))
           :do-not-induct t))
  :rule-classes nil)
