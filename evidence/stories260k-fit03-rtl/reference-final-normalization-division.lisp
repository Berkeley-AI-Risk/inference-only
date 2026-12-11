(in-package "ACL2")
(include-book "reference-final-normalization-argument"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable tp-read tp-write tp-transaction tp-decode tp-run-plan tp-run-block
                           m5d-computational-prefix-at-site s14-reference-span (tau-system))))

(defund s03-reference-final-normalization-division (lane rom tape)
  (let* ((pos (1- (len tape))) (index (m5d-pc-index 96 0 pos lane 0 0))
         (block (m5d-source-block 96 0 pos))
         (ram (m5d-computational-prefix-at-site 96 index 0 pos rom tape)))
    (tp-transaction (tp-decode block index) ram rom tape)))

(local (defthmd s03-both-final-normalization-sites-have-the-same-earlier-regions
  (equal (m5d-previous-regions 97 0 pos) (m5d-previous-regions 96 0 pos))
  :hints (("Goal"
           :in-theory (union-theories '(m5d-previous-regions (:e <)) (theory 'minimal-theory))))))

(local (defthmd s03-final-norm-division-and-saturation-are-successive-instructions-of-the-same-block
  (implies (natp lane)
    (and (equal (m5d-pc-index 96 0 pos lane 0 0) (+ (* 4 lane) 2))
         (equal (m5d-pc-index 97 0 pos lane 0 0) (+ (* 4 lane) 3))
         (equal (m5d-source-block 96 0 pos) (cadddr (tp-rms :final :x 64 0 pos)))
         (equal (m5d-source-block 97 0 pos) (m5d-source-block 96 0 pos))
         (equal (m5d-prior-clock-blocks 97 0 pos) (m5d-prior-clock-blocks 96 0 pos))))
  :hints (("Goal"
           :use s03-both-final-normalization-sites-have-the-same-earlier-regions
           :in-theory (e/d (m5d-pc-index m5d-pc-dim m5d-flat-index m5d-within-block m5d-body-width
                            m5d-layout m5d-local-blocks m5d-region-blocks m5d-source-region m5d-source-block
                            m5d-prior-clock-blocks tp-head tp-rms tp-block nth nthcdr take)
                           (m5d-previous-regions))
           :do-not-induct t))))

(local (defthmd s03-the-third-instruction-in-the-final-gain-row-divides-into-scalar-a
  (implies (natp lane)
    (equal (tp-transaction (tp-decode (cadddr (tp-rms :final :x 64 0 pos)) (+ (* 4 lane) 2)) ram rom tape)
           (let ((args (list (list '(:a) (tp-read '(:a) ram rom tape))
                             (list '(:den) (tp-read '(:den) ram rom tape)))))
             (list :div args '(:a) (tp-value :div args)))))
  :hints (("Goal"
           :use ((:instance s14-row-major-digits (r lane) (cols 4) (j 2)))
           :in-theory (e/d (tp-rms tp-block tp-decode tp-transaction tp-args tp-address
                            tp-indices tp-index tp-loop-env tp-product tp-get)
                           (tp-read tp-value floor mod))
           :do-not-induct t))))

(local (defthmd s03-the-final-division-target-and-integer-result-are-the-decoded-transaction-fields
  (let ((tx (tp-transaction (tp-decode (cadddr (tp-rms :final :x 64 0 pos)) (+ (* 4 lane) 2)) ram rom tape)))
    (implies (natp lane)
      (and (equal (car tx) :div) (equal (nth 2 tx) '(:a)) (integerp (nth 3 tx)))))
  :hints (("Goal"
           :use s03-the-third-instruction-in-the-final-gain-row-divides-into-scalar-a
           :in-theory (e/d (tp-value) (tp-rms floor round))
           :do-not-induct t))))

(local (defthmd s03-extending-the-plan-prefix-by-one-writes-its-decoded-transaction
  (implies (natp index)
    (equal (s14-reference-span (1+ index) 0 block entry rom tape)
           (let* ((ram (s14-reference-span index 0 block entry rom tape))
                  (tx (tp-transaction (tp-decode block index) ram rom tape)))
             (tp-write (nth 2 tx) (nth 3 tx) ram))))
  :hints (("Goal"
           :use ((:instance s14-reference-span-split (n index) (m 1) (i 0) (ram entry)))
           :expand ((:free (addr prior) (s14-reference-span 1 addr block prior rom tape))
                    (:free (addr prior) (s14-reference-span 0 addr block prior rom tape)))
           :do-not-induct t))))

(defthm stories260k-fit03-the-final-normalization-division-retirement-supplies-the-next-saturation-argument
  (implies (natp lane)
    (let ((tx (s03-reference-final-normalization-division lane rom tape)))
      (and (equal (car tx) :div) (equal (nth 2 tx) '(:a))
           (equal (s03-reference-final-normalization-divided-word lane rom tape) (nth 3 tx)))))
  :hints (("Goal"
           :use ((:instance s03-final-norm-division-and-saturation-are-successive-instructions-of-the-same-block
                            (pos (1- (len tape))))
                 (:instance s03-the-final-division-target-and-integer-result-are-the-decoded-transaction-fields
                            (pos (1- (len tape)))
                            (ram (m5d-computational-prefix-at-site 96 (m5d-pc-index 96 0 (1- (len tape)) lane 0 0)
                                                                  0 (1- (len tape)) rom tape)))
                 (:instance s03-extending-the-plan-prefix-by-one-writes-its-decoded-transaction
                            (index (+ (* 4 lane) 2)) (block (m5d-source-block 96 0 (1- (len tape))))
                            (entry (tp-run-plan (m5d-prior-clock-blocks 96 0 (1- (len tape))) nil rom tape))))
           :in-theory (e/d (s03-reference-final-normalization-division s03-reference-final-normalization-divided-word
                            m5d-computational-prefix-at-site s14-scratch-read-after-real-m1-write)
                           (tp-rms tp-count tp-value m5d-prior-clock-blocks m5d-pc-index m5d-source-block))
           :do-not-induct t))
  :rule-classes nil)
