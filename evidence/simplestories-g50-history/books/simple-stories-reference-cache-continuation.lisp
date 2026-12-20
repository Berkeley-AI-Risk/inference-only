(in-package "SV")

(include-book "simple-stories-reference-tape-split" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "simple-stories-reference-cache-prefix" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "simple-stories-reference-cache-retention" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defun fq468-reference-cache-layer-length-induct (layer count histories)
   (if (or (zp layer) (zp count))
       histories
     (fq468-reference-cache-layer-length-induct (1- layer) (1- count) (cdr histories)))))

(local
 (defthm fq468-reference-cache-layer-has-the-epoch-prefix-length
   (implies (and (natp layer) (natp count) (< layer count)
                 (fq468-simple-stories-cache-histories-end-at-position count position histories))
            (equal (len (nth layer histories)) position))
   :hints (("Goal"
            :induct (fq468-reference-cache-layer-length-induct layer count histories)
            :in-theory (enable fq468-simple-stories-cache-histories-end-at-position nth)
            :do-not '(generalize eliminate-destructors)))
   :rule-classes nil))

(defthm fq468-simple-stories-reference-cache-entries-survive-any-token-suffix
  (let* ((prefix-cache (cdr (fq468-simple-stories-reference-tape prefix 0 nil image)))
         (full-cache (cdr (fq468-simple-stories-reference-tape (append prefix suffix) 0 nil image))))
    (implies (and (natp layer) (< layer 6) (natp row) (< row (len prefix)))
             (equal (nth row (nth layer full-cache)) (nth row (nth layer prefix-cache)))))
  :hints (("Goal"
           :use ((:instance fq468-simple-stories-reference-cache-prefix-starts-at-zero-after-reset-or-clear
                   (tokens prefix))
                 (:instance fq468-reference-cache-layer-has-the-epoch-prefix-length
                   (count 6) (position (len prefix))
                   (histories (cdr (fq468-simple-stories-reference-tape prefix 0 nil image))))
                 (:instance fq468-simple-stories-reference-tape-composes-across-a-token-prefix
                   (position 0) (histories nil))
                 (:instance fq468-simple-stories-reference-tape-retains-an-existing-layer-cache-row
                   (tokens suffix) (position (len prefix))
                   (histories (cdr (fq468-simple-stories-reference-tape prefix 0 nil image)))))
           :in-theory (union-theories (theory 'minimal-theory)
                         '(acl2::cdr-cons acl2::commutativity-of-+ acl2::unicity-of-0
                           (:type-prescription len) (:definition fix) (:e natp)))
           :do-not-induct t))
  :rule-classes nil)
