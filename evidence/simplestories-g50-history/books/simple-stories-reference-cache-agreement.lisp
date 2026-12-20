(in-package "SV")

(include-book "simple-stories-reference-cache-continuation" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "attention-reference-cache-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(local
 (defthm fq468-reference-cache-row-matches-the-row-in-any-containing-prefix
   (implies (and (natp count) (<= count (len tokens))
                 (natp layer) (< layer 6) (natp row) (< row count))
            (equal (nth row (nth layer (cdr (fq468-simple-stories-reference-tape tokens 0 nil image))))
                   (nth row (nth layer (cdr (fq468-simple-stories-reference-tape
                                            (take count tokens) 0 nil image))))))
   :hints (("Goal"
            :use ((:instance fq468-simple-stories-reference-cache-entries-survive-any-token-suffix
                    (prefix (take count tokens)) (suffix (nthcdr count tokens))))
            :in-theory (e/d (acl2::append-of-take-and-nthcdr acl2::len-of-take)
                            (fq468-simple-stories-reference-tape take nth nthcdr len))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-simple-stories-shared-token-prefix-fixes-the-earlier-packed-cache-words
  (let ((left-cache (cdr (fq468-simple-stories-reference-tape left 0 nil image)))
        (right-cache (cdr (fq468-simple-stories-reference-tape right 0 nil image))))
    (implies (and (natp count) (<= count (len left)) (<= count (len right))
                  (natp layer) (< layer 6) (natp row) (< row count)
                  (equal (take count left) (take count right)))
             (equal (fq468-attention-reference-cache-words head (nth row (nth layer left-cache)))
                    (fq468-attention-reference-cache-words head (nth row (nth layer right-cache))))))
  :hints (("Goal"
           :use ((:instance fq468-reference-cache-row-matches-the-row-in-any-containing-prefix (tokens left))
                 (:instance fq468-reference-cache-row-matches-the-row-in-any-containing-prefix (tokens right)))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-simple-stories-extended-tape-retains-the-ordered-cache-rows-of-its-prefix
  (let* ((past (cdr (fq468-simple-stories-reference-tape prefix 0 nil image)))
         (extended (cdr (fq468-simple-stories-reference-tape (append prefix suffix) 0 nil image)))
         (count (len prefix)))
    (implies (and (natp layer) (< layer 6))
             (equal (take count (nth layer extended))
                    (take count (nth layer past)))))
  :hints
  (("Goal"
    :use ((:functional-instance acl2::equal-by-nths
            (acl2::equal-by-nths-hyp (lambda () (and (natp layer) (< layer 6))))
            (acl2::equal-by-nths-lhs
             (lambda () (take (len prefix)
                              (nth layer (cdr (fq468-simple-stories-reference-tape
                                               (append prefix suffix) 0 nil image))))))
            (acl2::equal-by-nths-rhs
             (lambda () (take (len prefix)
                              (nth layer (cdr (fq468-simple-stories-reference-tape prefix 0 nil image))))))))
    :in-theory (e/d (acl2::len-of-take)
                   ((tau-system) fq468-simple-stories-reference-tape append take nth len))
    :do-not-induct t)
   ("Subgoal 1"
    :use ((:instance fq468-simple-stories-reference-cache-entries-survive-any-token-suffix (row acl2::n)))
    :in-theory (e/d (acl2::len-of-take acl2::nth-of-take)
                   ((tau-system) fq468-simple-stories-reference-tape append take nth len))
    :do-not-induct t))
  :rule-classes nil)
