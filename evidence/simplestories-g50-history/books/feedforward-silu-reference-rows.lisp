(in-package "SV")

(include-book "feedforward-silu-arithmetic" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-silu-model-record (row gate up gate-exp up-exp image)
  (list row
        (fq468-silu-product (fq468-silu-table-value (fq468-silu-narrow-index (nth row gate) gate-exp) image)
                            (nth row up))
        (fq468-silu-source-exponent up-exp) (if (equal row 681) 1 0)))

(defun fq468-silu-ordered-model-records (n row gate up gate-exp up-exp image)
  (if (zp n)
      nil
    (cons (fq468-silu-model-record row gate up gate-exp up-exp image)
          (fq468-silu-ordered-model-records (1- n) (+ 1 row) gate up gate-exp up-exp image))))

(local
 (defun fq468-silu-reference-row-induct (n row index)
   (if (or (zp n) (zp index))
       row
     (fq468-silu-reference-row-induct (1- n) (+ 1 row) (1- index)))))

(local
 (defthm fq468-silu-selects-the-model-record-by-row
   (implies (and (natp row) (natp index) (< index (nfix n)))
            (equal (nth index (fq468-silu-ordered-model-records n row gate up gate-exp up-exp image))
                   (fq468-silu-model-record (+ row index) gate up gate-exp up-exp image)))
   :hints (("Goal"
            :induct (fq468-silu-reference-row-induct n row index)
            :in-theory (e/d (nth fq468-silu-ordered-model-records)
                            ((tau-system) fq468-silu-model-record))
            :do-not '(generalize eliminate-destructors))
           ("Subgoal *1/1"
            :expand ((fq468-silu-ordered-model-records n row gate up gate-exp up-exp image))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-silu-ordered-rows-use-the-reference-lookup-and-product
  (let ((selected (+ row index)))
    (implies (and (natp row) (natp index) (< index (nfix n))
                  (fq468-residual-mantissa-p (nth selected gate))
                  (fq468-residual-exponent-p gate-exp))
             (equal (nth index (fq468-silu-ordered-model-records n row gate up gate-exp up-exp image))
                    (list selected
                          (* (fq468-silu-table-value (fq468-silu-reference-index (nth selected gate) gate-exp)
                                                     image)
                             (nth selected up))
                          (- up-exp 10)
                          (if (equal selected 681) 1 0)))))
  :hints (("Goal"
           :use (fq468-silu-selects-the-model-record-by-row
                 (:instance fq468-silu-narrow-index-matches-the-reference-for-legal-exponents
                   (word (nth (+ row index) gate)) (exponent gate-exp)))
           :in-theory (union-theories (theory 'minimal-theory)
                         '(fq468-silu-model-record fq468-silu-product fq468-silu-source-exponent))
           :do-not-induct t))
  :rule-classes nil)
