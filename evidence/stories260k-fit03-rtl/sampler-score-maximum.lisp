(in-package "SV")
(include-book "sampler-scan"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun s03-signed-score-words (words)
  (if (endp words) nil
    (cons (logext 40 (car words)) (s03-signed-score-words (cdr words)))))

(defun s03-maximum-word (score previous)
  (if (> (logext 40 score) (logext 40 previous)) score previous))

(defun s03-fold-signed-score-maximum (words maximum)
  (if (endp words) maximum
    (s03-fold-signed-score-maximum (cdr words) (s03-maximum-word (car words) maximum))))

(local (defthm s03-signed-words-have-integer-scores
  (integer-listp (s03-signed-score-words words))))

(local (defthm s03-signed-score-words-is-nonempty-exactly-when-input-is
  (iff (consp (s03-signed-score-words words)) (consp words))))

(local (defthmd s03-fold-maximum-keeps-the-largest-signed-score
  (equal (logext 40 (s03-fold-signed-score-maximum words maximum))
         (if (endp words) (logext 40 maximum)
           (max (logext 40 maximum) (acl2::ts-maximum (s03-signed-score-words words)))))
  :hints (("Goal" :induct (s03-fold-signed-score-maximum words maximum)
           :in-theory (enable s03-maximum-word)))))

(defthm stories260k-fit03-folded-score-maximum-is-the-reference-maximum
  (implies (consp words)
    (equal (logext 40 (s03-fold-signed-score-maximum (cdr words) (car words)))
           (acl2::ts-maximum (s03-signed-score-words words))))
  :hints (("Goal"
           :use ((:instance s03-fold-maximum-keeps-the-largest-signed-score
                            (words (cdr words)) (maximum (car words))))
           :cases ((consp (cdr words)))
           :in-theory (disable s03-fold-signed-score-maximum)
           :do-not-induct t)))

(fgl::def-fgl-thm stories260k-fit03-first-score-defines-maximum-despite-unknown-bits
  (implies (and (unsigned-byte-p 40 word)
                (unsigned-byte-p 40 old-upper) (unsigned-byte-p 40 old-lower))
    (equal (svexlist-eval
            *s03-score-equations*
            (list* (cons "score_write" 1) (cons "score_index" 0) (cons "score" word)
                   (s03-live-sampler-env 0
                     (list (cons "maximum" (4vec old-upper old-lower))))))
           (list word 0)))
  :rule-classes nil)
