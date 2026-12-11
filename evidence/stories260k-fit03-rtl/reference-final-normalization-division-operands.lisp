(in-package "ACL2")
(include-book "reference-final-normalization-division"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "../stage-47/reference-fitted-scalar-widths/reference-fitted-scalar-widths" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "rms-complete/rms-complete" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable tp-read tp-write tp-transaction tp-decode tp-run-plan tp-run-block
                           m5d-computational-prefix-at-site s14-reference-span
                           stories260k-fixed-rom (:e stories260k-fixed-rom) (tau-system))))

(defund s03-reference-final-normalization-division-ram (lane rom tape)
  (let* ((pos (1- (len tape))) (index (m5d-pc-index 96 0 pos lane 0 0)))
    (m5d-computational-prefix-at-site 96 index 0 pos rom tape)))

(local (defthmd s03-the-final-division-site-selects-the-third-index-of-its-gain-lane
  (implies (natp lane)
    (and (equal (m5d-pc-index 96 0 pos lane 0 0) (+ (* 4 lane) 2))
         (equal (m5d-source-block 96 0 pos) (cadddr (tp-rms :final :x 64 0 pos)))
         (equal (take (car (m5d-layout 96)) (m5d-region-blocks 96 0 pos)) (take 3 (tp-rms :final :x 64 0 pos)))))
  :hints (("Goal"
           :in-theory (enable m5d-pc-index m5d-pc-dim m5d-flat-index m5d-within-block m5d-body-width
                              m5d-layout m5d-local-blocks m5d-region-blocks m5d-source-region m5d-source-block
                              tp-head tp-rms tp-block nth nthcdr take)
           :do-not-induct t))))

(local (defthmd s03-the-division-operation-reads-a-and-den-and-writes-back-to-a
  (let* ((block (cadddr (tp-rms :final :x 64 0 pos)))
         (args (list (list '(:a) (tp-read '(:a) ram rom tape))
                     (list '(:den) (tp-read '(:den) ram rom tape)))))
    (implies (natp lane)
      (equal (tp-transaction (tp-decode block (+ (* 4 lane) 2)) ram rom tape)
             (list :div args '(:a) (tp-value :div args)))))
  :hints (("Goal"
           :use ((:instance s14-row-major-digits (r lane) (cols 4) (j 2)))
           :in-theory (e/d (tp-rms tp-block tp-decode tp-transaction tp-args tp-address
                            tp-indices tp-index tp-loop-env tp-product tp-get)
                           (tp-read tp-value floor mod))
           :do-not-induct t))))

(defthm stories260k-fit03-the-final-normalization-division-transaction-reads-the-reference-numerator-and-root
  (let* ((ram (s03-reference-final-normalization-division-ram lane rom tape))
         (args (list (list '(:a) (tp-read '(:a) ram rom tape))
                     (list '(:den) (tp-read '(:den) ram rom tape)))))
    (implies (natp lane)
      (equal (s03-reference-final-normalization-division lane rom tape)
             (list :div args '(:a) (tp-value :div args)))))
  :hints (("Goal"
           :use ((:instance s03-the-final-division-site-selects-the-third-index-of-its-gain-lane (pos (1- (len tape))))
                 (:instance s03-the-division-operation-reads-a-and-den-and-writes-back-to-a
                            (pos (1- (len tape))) (ram (s03-reference-final-normalization-division-ram lane rom tape))))
           :in-theory (union-theories '(s03-reference-final-normalization-division s03-reference-final-normalization-division-ram)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)

(local (defthmd s03-two-multiplies-in-a-gain-lane-leave-the-reference-divisor-unchanged
  (implies (natp lane)
    (equal (tp-read '(:den) (s14-reference-span 2 (* 4 lane) (cadddr (tp-rms :final :x 64 0 pos)) ram rom tape) rom tape)
           (tp-read '(:den) ram rom tape)))
  :hints (("Goal"
           :use ((:instance s14-rms-normalize-one-real-coordinate (gain :final) (ell 0) (i lane)))
           :in-theory (e/d (s14-scratch-read-after-real-m1-write) (tp-rms s14-m1-op s14-rms-gained-numerator))
           :do-not-induct t))))

(local (defthmd s03-the-gain-prefix-before-a-division-keeps-the-root-calculated-by-the-initial-blocks
  (implies (natp lane)
    (equal (tp-read '(:den) (s14-reference-span (+ (* 4 lane) 2) 0 (cadddr (tp-rms :final :x 64 0 pos)) ram rom tape) rom tape)
           (tp-read '(:den) ram rom tape)))
  :hints (("Goal"
           :use ((:instance s14-reference-span-split (n (* 4 lane)) (m 2) (i 0)
                            (block (cadddr (tp-rms :final :x 64 0 pos))))
                 (:instance s14-rms-final-row-order-matches-reference-block (gain :final) (ell 0) (i 0) (n lane))
                 (:instance s14-rms-all-gained-rows-are-disjoint (gain :final) (ell 0) (i 0) (n lane) (q lane))
                 (:instance s03-two-multiplies-in-a-gain-lane-leave-the-reference-divisor-unchanged
                            (ram (s14-reference-span (* 4 lane) 0 (cadddr (tp-rms :final :x 64 0 pos)) ram rom tape))))
           :in-theory (disable tp-rms s14-rms-populate-rows s14-rms-gained-coordinate)
           :do-not-induct t))))

(local (defthmd s03-a-nonempty-tape-has-a-natural-last-position-and-exact-length
  (implies (consp tape)
    (and (< 0 (len tape))
         (natp (1- (len tape)))
         (equal (1+ (1- (len tape))) (len tape))))
  :hints (("Goal" :in-theory (enable len natp)))))

(defthm stories260k-fit03-the-final-normalization-reference-divisor-is-positive-at-every-lane
  (implies (and (consp tape) (natp lane))
    (posp (tp-read '(:den) (s03-reference-final-normalization-division-ram lane rom tape) rom tape)))
  :hints (("Goal"
           :use (s03-a-nonempty-tape-has-a-natural-last-position-and-exact-length
                 (:instance s03-the-final-division-site-selects-the-third-index-of-its-gain-lane (pos (1- (len tape))))
                 (:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
                            (pc 96) (ell 0) (pos (1- (len tape))) (index (m5d-pc-index 96 0 (1- (len tape)) lane 0 0)))
                 (:instance s14-rms-den-read-from-arbitrary-initial-scratch
                            (gain :final) (ell 0) (pos (1- (len tape)))
                            (ram (s14-run-token-prefix (len tape) 0 nil rom tape)))
                 (:instance s03-the-gain-prefix-before-a-division-keeps-the-root-calculated-by-the-initial-blocks
                            (pos (1- (len tape)))
                            (ram (tp-run-plan (take 3 (tp-rms :final :x 64 0 (1- (len tape))))
                                              (s14-run-token-prefix (len tape) 0 nil rom tape) rom tape))))
           :in-theory (e/d (s03-reference-final-normalization-division-ram)
                           (s14-run-token-prefix len m5d-pc-index m5d-layout m5d-region-blocks m5d-source-block
                            tp-rms take s14-rms-scan s14-rms-input-sequence s14-m1-op posp))
           :do-not-induct t))
  :rule-classes nil)

(local (defthmd s03-the-final-division-coordinates-are-valid-for-a-nonempty-tape-up-to-capacity
  (let ((pos (1- (len tape))))
    (implies (and (consp tape) (<= (len tape) 128) (natp lane) (< lane 64))
      (m5d-live-coordinate-p 96 2 lane 0 0 0 pos pos)))
  :hints (("Goal"
           :use s03-a-nonempty-tape-has-a-natural-last-position-and-exact-length
           :in-theory (enable m5d-live-coordinate-p m5d-hardware-coordinate-p m5d-pc-slot m5d-pc-dim
                              m5d-source-block m5d-local-blocks m5d-region-blocks m5d-source-region
                              m5d-layout m5d-within-block tp-slot tp-head tp-rms tp-block nth nthcdr)
           :do-not-induct t))))

(defthm stories260k-fit03-the-final-normalization-divider-operands-and-result-fit-the-actual-scalar-lanes
  (let* ((rom (stories260k-fixed-rom))
         (tx (s03-reference-final-normalization-division lane rom tape)))
    (implies (and (consp tape) (<= (len tape) 128) (natp lane) (< lane 64) (m5dp-token-list-p tape))
      (and (signed-byte-p 64 (cadar (cadr tx)))
           (posp (cadadr (cadr tx)))
           (signed-byte-p 48 (cadadr (cadr tx)))
           (signed-byte-p 64 (nth 3 tx)))))
  :hints (("Goal"
           :use (s03-the-final-division-coordinates-are-valid-for-a-nonempty-tape-up-to-capacity
                 (:instance m5d-every-fitted-prefix-transaction-fits-the-original-scalar-lanes
                            (pc 96) (age 2) (i lane) (j 0) (k 0) (ell 0) (pos (1- (len tape))) (limit (1- (len tape))))
                 (:instance stories260k-fit03-the-final-normalization-division-transaction-reads-the-reference-numerator-and-root
                            (rom (stories260k-fixed-rom)))
                 (:instance stories260k-fit03-the-final-normalization-reference-divisor-is-positive-at-every-lane (rom (stories260k-fixed-rom))))
           :in-theory (e/d (s03-reference-final-normalization-division m5d-fitted-prefix-transaction m5d-original-scalar-transaction-fits
                            m5d-original-scalar-arguments-fit m5d-original-scalar-value-fits m5d-original-scalar-width)
                           (m5d-pc-index m5d-source-block tp-value signed-byte-p posp m5dp-token-list-p))
           :do-not-induct t))
  :rule-classes nil)
