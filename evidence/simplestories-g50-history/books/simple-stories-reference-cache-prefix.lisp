(in-package "SV")

(include-book "simple-stories-reference-tape" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun fq468-simple-stories-cache-histories-end-at-position (n position histories)
  (if (zp n)
      t
    (and (equal (len (car histories)) position)
         (fq468-simple-stories-cache-histories-end-at-position (1- n) position (cdr histories)))))

(local (defthm fq468-reference-position-extension-advances-all-history-lengths
  (implies (and (fq468-simple-stories-cache-histories-end-at-position n position before)
                (fq468-simple-stories-cache-histories-extend-one-position n before after))
           (fq468-simple-stories-cache-histories-end-at-position n (+ 1 position) after))
  :hints (("Goal"
           :induct (fq468-simple-stories-cache-histories-extend-one-position n before after)
           :in-theory (disable (tau-system) take list-fix)
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil))

(defthm fq468-simple-stories-reference-step-advances-every-layer-cache-to-the-next-position
  (implies (fq468-simple-stories-cache-histories-end-at-position n position histories)
           (fq468-simple-stories-cache-histories-end-at-position
            n (+ 1 position)
            (cdr (fq468-simple-stories-reference-position n layer token position hidden histories image))))
  :hints (("Goal"
           :use (fq468-simple-stories-reference-position-preserves-every-earlier-cache-entry
                 (:instance fq468-reference-position-extension-advances-all-history-lengths
                   (before histories)
                   (after (cdr (fq468-simple-stories-reference-position n layer token position hidden histories image)))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-simple-stories-reference-tape-caches-exactly-the-processed-token-prefix
  (implies (and (natp position) (fq468-simple-stories-cache-histories-end-at-position 6 position histories))
           (fq468-simple-stories-cache-histories-end-at-position
            6 (+ position (len tokens)) (cdr (fq468-simple-stories-reference-tape tokens position histories image))))
  :hints (("Goal"
           :induct (fq468-simple-stories-reference-tape tokens position histories image)
           :in-theory (disable (tau-system) fq468-simple-stories-cache-histories-end-at-position
                               fq468-simple-stories-reference-position fq468-simple-stories-reference-greedy
                               acl2::ssv-embedding)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance fq468-simple-stories-reference-step-advances-every-layer-cache-to-the-next-position
                   (n 6) (layer 0) (token (car tokens)) (hidden (acl2::ssv-embedding (car tokens) image))))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-simple-stories-reference-cache-prefix-starts-at-zero-after-reset-or-clear
  (fq468-simple-stories-cache-histories-end-at-position
   6 (len tokens) (cdr (fq468-simple-stories-reference-tape tokens 0 nil image)))
  :hints (("Goal"
           :use ((:instance fq468-simple-stories-reference-tape-caches-exactly-the-processed-token-prefix
                   (position 0) (histories nil)))
           :in-theory (union-theories (theory 'minimal-theory)
                        '(acl2::commutativity-of-+ acl2::unicity-of-0
                          (:definition fix) (:type-prescription len)
                          (:e natp) (:e fq468-simple-stories-cache-histories-end-at-position)))
           :do-not-induct t))
  :rule-classes nil)
