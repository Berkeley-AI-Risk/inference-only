(in-package "ACL2")
(include-book "reference-final-normalization-division-operands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable tp-read tp-write tp-transaction tp-decode tp-run-plan tp-run-block
                           m5d-computational-prefix-at-site s14-reference-span
                           s14-rms-gained-numerator s14-rms-gained-coordinate s14-rms-scan
                           s14-rms-input-sequence s14-m1-op (tau-system))))

(defund s03-final-normalization-reference-denominator (ram rom tape)
  (let* ((xs (s14-rms-input-sequence 0 64 ram rom tape))
         (squares (s14-rms-scan xs 0))
         (radicand (s14-m1-op :mac 10737 squares 256)))
    (s14-m1-op :isqrt radicand 0 0)))

(local (defthmd s03-the-canonical-division-index-is-the-third-operation-of-its-gain-row
  (implies (natp lane)
    (and (equal (m5d-pc-index 96 0 pos lane 0 0) (+ (* 4 lane) 2))
         (equal (m5d-source-block 96 0 pos) (cadddr (tp-rms :final :x 64 0 pos)))
         (equal (take (car (m5d-layout 96)) (m5d-region-blocks 96 0 pos)) (take 3 (tp-rms :final :x 64 0 pos)))))
  :hints (("Goal"
           :in-theory (enable m5d-pc-index m5d-pc-dim m5d-flat-index m5d-within-block m5d-body-width
                              m5d-layout m5d-local-blocks m5d-region-blocks m5d-source-region m5d-source-block
                              tp-head tp-rms tp-block nth nthcdr take)
           :do-not-induct t))))

(local (defthm s03-the-reference-two-gain-products-have-an-integer-result
  (implies (and (integerp x) (integerp gain))
    (integerp (s14-rms-gained-numerator x gain)))
  :hints (("Goal" :in-theory (enable s14-rms-gained-numerator s14-m1-op tp-value)))
  :rule-classes :type-prescription))

(local (defthmd s03-the-two-current-gain-multiplies-set-a-and-frame-den
  (let* ((block (cadddr (tp-rms :final :x 64 0 pos)))
         (after (s14-reference-span 2 (* 4 lane) block ram rom tape))
         (x (tp-read (list :x lane) ram rom tape))
         (gain (tp-read (list :rom :final 0 0 lane) nil rom nil)))
    (implies (natp lane)
      (and (equal (tp-read '(:a) after rom tape) (s14-rms-gained-numerator x gain))
           (equal (tp-read '(:den) after rom tape) (tp-read '(:den) ram rom tape)))))
  :hints (("Goal"
           :use ((:instance s14-rms-normalize-one-real-coordinate (gain :final) (ell 0) (i lane)))
           :in-theory (enable s14-scratch-read-after-real-m1-write ifix)
           :do-not-induct t))))

(local (defthmd s03-the-previous-gain-rows-preserve-the-activation-and-root-used-by-the-next-two-multiplies
  (let* ((block (cadddr (tp-rms :final :x 64 0 pos)))
         (after (s14-reference-span (+ (* 4 lane) 2) 0 block ram rom tape))
         (x (tp-read (list :x lane) ram rom tape))
         (gain (tp-read (list :rom :final 0 0 lane) nil rom nil)))
    (implies (natp lane)
      (and (equal (tp-read '(:a) after rom tape) (s14-rms-gained-numerator x gain))
           (equal (tp-read '(:den) after rom tape) (tp-read '(:den) ram rom tape)))))
  :hints (("Goal"
           :use ((:instance s14-reference-span-split (n (* 4 lane)) (m 2) (i 0)
                            (block (cadddr (tp-rms :final :x 64 0 pos))))
                 (:instance s14-rms-final-row-order-matches-reference-block (gain :final) (ell 0) (i 0) (n lane))
                 (:instance s14-rms-all-gained-rows-are-disjoint (gain :final) (ell 0) (i 0) (n lane) (q lane))
                 (:instance s03-the-two-current-gain-multiplies-set-a-and-frame-den
                            (ram (s14-reference-span (* 4 lane) 0 (cadddr (tp-rms :final :x 64 0 pos)) ram rom tape))))
           :in-theory (disable tp-rms s14-rms-populate-rows s14-rms-gained-word)
           :do-not-induct t))))

(local (defthmd s03-the-final-normalization-position-is-in-range-on-a-nonempty-tape
  (implies (consp tape)
    (and (< 0 (len tape))
         (natp (1- (len tape)))
         (equal (1+ (1- (len tape))) (len tape))))
  :hints (("Goal" :in-theory (enable len natp)))))

(local (defthmd s03-the-final-division-prefix-uses-all-the-input-positions-and-the-current-normalization-row
  (let* ((pos (1- (len tape)))
         (entry (s03-fresh-model-before-final-normalization rom tape))
         (rooted (tp-run-plan (take 3 (tp-rms :final :x 64 0 pos)) entry rom tape)))
    (implies (and (consp tape) (natp lane))
      (equal (s03-reference-final-normalization-division-ram lane rom tape)
             (s14-reference-span (+ (* 4 lane) 2) 0 (cadddr (tp-rms :final :x 64 0 pos)) rooted rom tape))))
  :hints (("Goal"
           :use (s03-the-final-normalization-position-is-in-range-on-a-nonempty-tape
                 (:instance s03-the-canonical-division-index-is-the-third-operation-of-its-gain-row (pos (1- (len tape))))
                 (:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
                            (pc 96) (ell 0) (pos (1- (len tape))) (index (m5d-pc-index 96 0 (1- (len tape)) lane 0 0))))
           :in-theory (e/d (s03-reference-final-normalization-division-ram s03-fresh-model-before-final-normalization)
                           (s14-run-token-prefix len m5d-pc-index m5d-layout m5d-region-blocks m5d-source-block tp-rms take))
           :do-not-induct t))))

(defthm stories260k-fit03-the-final-divider-reference-inputs-are-the-two-gain-products-and-root-of-the-fresh-activation-bank
  (let* ((entry (s03-fresh-model-before-final-normalization rom tape))
         (x (tp-read (list :x lane) entry rom tape))
         (gain (tp-read (list :rom :final 0 0 lane) nil rom nil))
         (tx (s03-reference-final-normalization-division lane rom tape)))
    (implies (and (consp tape) (natp lane))
      (and (equal (cadar (cadr tx)) (s14-rms-gained-numerator x gain))
           (equal (cadadr (cadr tx)) (s03-final-normalization-reference-denominator entry rom tape)))))
  :hints (("Goal"
           :use (stories260k-fit03-the-final-normalization-division-transaction-reads-the-reference-numerator-and-root
                 s03-the-final-division-prefix-uses-all-the-input-positions-and-the-current-normalization-row
                 (:instance s03-the-previous-gain-rows-preserve-the-activation-and-root-used-by-the-next-two-multiplies
                            (pos (1- (len tape)))
                            (ram (tp-run-plan (take 3 (tp-rms :final :x 64 0 (1- (len tape))))
                                              (s03-fresh-model-before-final-normalization rom tape) rom tape)))
                 (:instance s14-real-first-three-rms-blocks-preserve-every-source-coordinate
                            (gain :final) (ell 0) (pos (1- (len tape))) (q lane)
                            (ram (s03-fresh-model-before-final-normalization rom tape)))
                 (:instance s14-rms-den-read-from-arbitrary-initial-scratch
                            (gain :final) (ell 0) (pos (1- (len tape)))
                            (ram (s03-fresh-model-before-final-normalization rom tape))))
           :in-theory (union-theories '(s03-final-normalization-reference-denominator car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
