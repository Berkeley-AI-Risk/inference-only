(in-package "SV")

(include-book "projection-emit-complete" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-postscale-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-projection-model-row-record (row xs stripes meta input-exp)
  (list row
        (nth row (acl2::ssv-group-values xs stripes meta 0))
        (nth row (acl2::ssv-group-exponents input-exp meta 0))))

(defun fq468-projection-model-row-records (rows xs stripes meta input-exp)
  (if (endp rows)
      nil
    (cons (fq468-projection-model-row-record (car rows) xs stripes meta input-exp)
          (fq468-projection-model-row-records (cdr rows) xs stripes meta input-exp))))

(local (defthm fq468-projection-model-records-for-appended-rows
  (equal (fq468-projection-model-row-records (append left right) xs stripes meta input-exp)
         (append (fq468-projection-model-row-records left xs stripes meta input-exp)
                 (fq468-projection-model-row-records right xs stripes meta input-exp)))))

(local (defthm fq468-projection-observed-rows-for-appended-results
  (equal (fq468-projection-emit-observed-rows (append left right))
         (append (fq468-projection-emit-observed-rows left)
                 (fq468-projection-emit-observed-rows right)))))

(local (defthm fq468-projection-model-record-for-single-observed-result
  (equal (fq468-projection-model-row-records
          (fq468-projection-emit-observed-rows (list record)) xs stripes meta input-exp)
         (list (fq468-projection-model-row-record (car record) xs stripes meta input-exp)))))

(local (defthm fq468-projection-model-records-for-empty-results
  (equal (fq468-projection-model-row-records nil xs stripes meta input-exp) nil)))

(local (defthm fq468-projection-remove-base-before-reference-lookup
  (implies (equal absolute (+ base row))
           (equal (nth (- absolute base) records) (nth row records)))
  :hints (("Goal" :cases ((acl2-numberp row)))
          ("Subgoal 2" :expand ((nth row records) (nth 0 records))))
  :rule-classes nil))

(local (defthm fq468-projection-accepted-row-has-reference-payload
  (let* ((clock (+ k (* 2 n)))
         (record (fq468-projection-scale-output-record engine clock outs)))
    (implies (and (natp k) (natp n)
                  (equal (fq468-projection-scale-captured-stages engine tiles k outs) '(nil nil nil nil))
                  (fq468-projection-scale-window n k engine tiles outs)
                  (fq468-projection-scale-model-window n k engine tiles xs stripes meta input-exp outs)
                  (equal (len xs) 256) (fq468-projection-a16-list-p xs)
                  (fq468-projection-scale-output-clock engine clock outs)
                  (fq468-projection-scale-takes-result engine clock outs))
             (equal record (fq468-projection-model-row-record (car record) xs stripes meta input-exp))))
  :hints (("Goal" :use (fq468-projection-offered-raw-row-and-exponent-match-the-model
                         (:instance fq468-projection-remove-base-before-reference-lookup
                          (base (fq468-projection-tile-pin 'row-base engine (+ k (* 2 n)) outs))
                          (absolute (fq468-projection-tile-pin 'result-row engine (+ k (* 2 n)) outs))
                          (row (cadr (nth 3 (fq468-projection-scale-history n k engine tiles outs))))
                          (records (acl2::ssv-group-values xs stripes meta 0)))
                         (:instance fq468-projection-remove-base-before-reference-lookup
                          (base (fq468-projection-tile-pin 'row-base engine (+ k (* 2 n)) outs))
                          (absolute (fq468-projection-tile-pin 'result-row engine (+ k (* 2 n)) outs))
                          (row (cadr (nth 3 (fq468-projection-scale-history n k engine tiles outs))))
                          (records (acl2::ssv-group-exponents input-exp meta 0))))
           :in-theory (e/d (fq468-projection-scale-output-record fq468-projection-scale-takes-result
                            fq468-projection-model-row-record)
                           (fq468-projection-scale-output-clock fq468-projection-scale-window
                            fq468-projection-scale-model-window fq468-projection-scale-history
                            acl2::ssv-group-values acl2::ssv-group-exponents nth logext))
           :do-not '(generalize eliminate-destructors)
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-projection-accepted-results-are-the-model-records-for-their-rows
  (let ((records (fq468-projection-scale-observed-results n k engine outs)))
    (implies (and (natp k) (natp n)
                  (equal (fq468-projection-scale-captured-stages engine tiles k outs) '(nil nil nil nil))
                  (fq468-projection-scale-window n k engine tiles outs)
                  (fq468-projection-scale-retirement-window n k engine outs)
                  (fq468-projection-scale-model-window n k engine tiles xs stripes meta input-exp outs)
                  (equal (len xs) 256) (fq468-projection-a16-list-p xs))
             (equal records (fq468-projection-model-row-records
                             (fq468-projection-emit-observed-rows records) xs stripes meta input-exp))))
  :hints (("Goal" :induct (fq468-projection-scale-observed-results n k engine outs)
           :in-theory (disable fq468-projection-emit-observed-rows fq468-projection-model-row-records
                               fq468-projection-scale-history))
          ("Subgoal *1/2"
           :use ((:instance fq468-projection-accepted-row-has-reference-payload (n (1- n))))
           :expand ((fq468-projection-scale-window n k engine tiles outs)
                    (fq468-projection-scale-model-window n k engine tiles xs stripes meta input-exp outs)
                    (fq468-projection-scale-retirement-window n k engine outs))))
  :rule-classes nil)

(defthm fq468-projection-wrapper-receives-the-complete-reference-group-at-done
  (implies (and (natp k) (posp n) (posp lanes) (<= lanes 64)
                (equal (fq468-projection-emit-count engine k outs) 0)
                (equal (fq468-projection-scale-captured-stages engine tiles k outs) '(nil nil nil nil))
                (fq468-projection-scale-window n k engine tiles outs)
                (fq468-projection-scale-retirement-window n k engine outs)
                (fq468-projection-emit-window n k lanes engine outs)
                (fq468-projection-scale-model-window n k engine tiles xs stripes meta input-exp outs)
                (fq468-projection-wrapper-result-window n k engine wrapper outs)
                (equal (len xs) 256) (fq468-projection-a16-list-p xs)
                (equal (fq468-projection-engine-phase engine (+ k (* 2 n)) outs) 5))
           (equal (fq468-projection-wrapper-observed-results n k engine wrapper outs)
                  (fq468-projection-model-row-records
                   (fq468-projection-emit-row-prefix lanes) xs stripes meta input-exp)))
  :hints (("Goal"
           :use (fq468-projection-accepted-results-are-the-model-records-for-their-rows
                 fq468-projection-wrapper-publishes-the-same-ordered-result-records
                 fq468-projection-wrapper-has-received-the-complete-group-at-done)
           :in-theory (disable fq468-projection-scale-window fq468-projection-scale-model-window
                               fq468-projection-emit-window fq468-projection-scale-retirement-window
                               fq468-projection-wrapper-result-window fq468-projection-a16-list-p
                               fq468-projection-scale-observed-results fq468-projection-wrapper-observed-results
                               fq468-projection-emit-row-prefix fq468-projection-emit-observed-rows
                               fq468-projection-model-row-records)
           :do-not-induct t))
  :rule-classes nil)
