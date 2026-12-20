(in-package "SV")

(include-book "simple-stories-reference-tape" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(defthm fq468-simple-stories-reference-tape-composes-across-a-token-prefix
  (let* ((before (fq468-simple-stories-reference-tape prefix position histories image))
         (after (fq468-simple-stories-reference-tape suffix (+ position (len prefix)) (cdr before) image)))
    (implies (natp position)
             (equal (fq468-simple-stories-reference-tape (append prefix suffix) position histories image)
                    (cons (append (car before) (car after)) (cdr after)))))
  :hints (("Goal"
           :induct (fq468-simple-stories-reference-tape prefix position histories image)
           :in-theory (disable (tau-system) fq468-simple-stories-reference-position
                               fq468-simple-stories-reference-greedy acl2::ssv-embedding)
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

(local (defthm fq468-reference-tape-replies-form-a-true-list
  (true-listp (car (fq468-simple-stories-reference-tape tokens position histories image)))
  :hints (("Goal" :induct (fq468-simple-stories-reference-tape tokens position histories image)
           :in-theory (disable (tau-system) fq468-simple-stories-reference-position
                               fq468-simple-stories-reference-greedy acl2::ssv-embedding)
           :do-not '(generalize eliminate-destructors)))))

(defthm fq468-simple-stories-reference-replies-to-a-prefix-are-independent-of-later-tokens
  (implies (natp position)
           (equal (take (len prefix) (car (fq468-simple-stories-reference-tape
                                           (append prefix suffix) position histories image)))
                  (car (fq468-simple-stories-reference-tape prefix position histories image))))
  :hints (("Goal"
           :use (fq468-simple-stories-reference-tape-composes-across-a-token-prefix
                 (:instance fq468-simple-stories-reference-tape-has-one-reply-per-token (tokens prefix)))
           :in-theory (disable (tau-system) fq468-simple-stories-reference-tape len)
           :do-not-induct t))
  :rule-classes nil)
