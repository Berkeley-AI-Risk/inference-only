(in-package "SV")
(include-book "source-sampler-score-pass"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-numerical-execution"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-reading-the-score-bank-is-the-conjunction-of-its-addressed-rows
  (implies (and (natp row) (<= (+ row (len words)) 512)
                (s03-bank-matches-the-reference-list-p words row packed))
    (s03-read-unprocessed-scores-p words row packed))
  :hints (("Goal" :induct (s03-read-unprocessed-scores-p words row packed)
           :in-theory (disable s03-bank-matches-the-reference-list-p s03-read-physical-sampler-row))
          ("Subgoal *1/2"
           :use ((:instance s03-bank-matches-the-reference-list-p-necc (probe row))
                 (:instance s03-bank-matches-the-reference-list-p-necc
                            (probe (s03-bank-matches-the-reference-list-p-witness (cdr words) (1+ row) packed))))
           :expand ((s03-bank-matches-the-reference-list-p (cdr words) (1+ row) packed))
           :in-theory (enable unsigned-byte-p integer-range-p)))))

(local (defthmd s03-the-complete-score-pass-provides-the-mass-stage-addressed-words
  (let ((packed (car (cddddr (s03-run-local-score-pass words 0 saved)))))
    (implies (and (s03-typed-sampler-registers-p saved) (equal (car saved) 0)
                  (equal (len words) 512) (s03-score-words-p words))
      (s03-read-unprocessed-scores-p words 0 packed)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-ordered-local-score-clocks-install-their-supplied-score-words
                            (index 0)
                            (probe (s03-bank-matches-the-reference-list-p-witness
                                    words 0 (car (cddddr (s03-run-local-score-pass words 0 saved))))))
                 (:instance s03-reading-the-score-bank-is-the-conjunction-of-its-addressed-rows
                            (row 0) (packed (car (cddddr (s03-run-local-score-pass words 0 saved))))))
           :expand ((s03-bank-matches-the-reference-list-p
                     words 0 (car (cddddr (s03-run-local-score-pass words 0 saved)))))
           :in-theory (e/d (unsigned-byte-p integer-range-p)
                           (s03-typed-sampler-registers-p s03-read-unprocessed-scores-p
                            s03-bank-matches-the-reference-list-p s03-read-physical-sampler-row
                            s03-run-local-score-pass))))))

(local (defthm s03-defined-score-words-are-bounded-by-any-larger-reference-maximum
  (implies (and (s03-score-words-p words)
                (implies (consp words)
                  (<= (acl2::ts-maximum (s03-signed-score-words words)) (logext 40 maximum))))
    (s03-bounded-score-words-p words maximum))
  :hints (("Goal" :induct (s03-score-words-p words)
           :in-theory (enable s03-score-words-p s03-signed-score-words s03-bounded-score-words-p acl2::ts-maximum)))))

(local (defthm s03-folded-maximum-word-is-still-a-defined-score
  (implies (and (s03-score-words-p words) (unsigned-byte-p 40 maximum))
    (unsigned-byte-p 40 (s03-fold-signed-score-maximum words maximum)))
  :hints (("Goal" :induct (s03-fold-signed-score-maximum words maximum)
           :in-theory (enable s03-fold-signed-score-maximum s03-maximum-word)))))

(local (defthmd s03-entry-row-and-maximum-are-the-second-and-fourth-saved-fields
  (and (equal (nth 1 saved) (cadr saved))
       (equal (nth 3 saved) (cadddr saved)))
  :hints (("Goal" :in-theory (enable nth)))))

(defthm stories260k-fit03-complete-score-load-establishes-the-local-sampling-entry-with-defined-seed-words
  (let ((after (s03-run-local-score-pass words 0 saved)))
    (implies (and (s03-typed-sampler-registers-p saved) (equal (car saved) 0)
                  (equal (len words) 512) (s03-score-words-p words)
                  (unsigned-byte-p 64 (nth 13 after)) (unsigned-byte-p 64 (nth 14 after)))
      (s03-local-sampling-entry-p words after)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-local-score-pass-sets-the-folded-maximum-and-ends-in-mass-phase
                            (index 0))
                 s03-the-complete-score-pass-provides-the-mass-stage-addressed-words
                 stories260k-fit03-folded-score-maximum-is-the-reference-maximum
                 (:instance s03-folded-maximum-word-is-still-a-defined-score
                            (words (cdr words)) (maximum (car words)))
                 (:instance s03-defined-score-words-are-bounded-by-any-larger-reference-maximum
                            (maximum (s03-fold-signed-score-maximum (cdr words) (car words)))))
           :in-theory (union-theories '(s03-local-sampling-entry-p s03-local-mass-pass-ready-p
                                       s03-entry-row-and-maximum-are-the-second-and-fourth-saved-fields
                                       s03-score-words-p acl2::len-when-atom (:e len) (:e equal) (:e not) (:e <)
                                       (:e binary-+) (:e binary-*) (:e unsigned-byte-p) (:e natp)
                                       (:type-prescription len))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
