(in-package "ACL2")
(include-book "reference-sampled-head-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "rms-normalize/rms-normalize" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/take" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable tp-run-plan tp-run-block tp-transaction tp-decode tp-read tp-write
                           m5d-computational-prefix-at-site s14-reference-span
                           s14-reference-span-is-the-m1-block-suffix (tau-system))))

(local (defthmd s03-final-normalization-retirement-is-the-fourth-word-of-the-gain-row
  (implies (natp lane)
    (and (equal (m5d-pc-index 97 0 pos lane 0 0) (+ (* 4 lane) 3))
         (equal (m5d-source-block 97 0 pos) (cadddr (tp-rms :final :x 64 0 pos)))
         (equal (take (car (m5d-layout 97)) (m5d-region-blocks 97 0 pos))
                (take 3 (tp-rms :final :x 64 0 pos)))))
  :hints (("Goal"
           :in-theory (enable m5d-pc-index m5d-pc-dim m5d-flat-index m5d-within-block m5d-body-width
                              m5d-layout m5d-local-blocks m5d-region-blocks m5d-source-region m5d-source-block
                              tp-head tp-rms tp-block nth nthcdr take)
           :do-not-induct t))))

(defund s03-reference-final-normalization-retirement (lane rom tape)
  (let* ((pos (1- (len tape)))
         (index (m5d-pc-index 97 0 pos lane 0 0))
         (block (m5d-source-block 97 0 pos))
         (before (m5d-computational-prefix-at-site 97 index 0 pos rom tape)))
    (tp-transaction (tp-decode block index) before rom tape)))

(local (defthmd s03-the-reference-saturation-transaction-targets-its-own-lane
  (let* ((block (cadddr (tp-rms :final :x 64 0 pos)))
         (tx (tp-transaction (tp-decode block (+ (* 4 lane) 3)) ram rom tape)))
    (implies (natp lane)
      (and (equal (car tx) :sat) (equal (nth 2 tx) (list :n lane))
           (integerp (nth 3 tx)))))
  :hints (("Goal"
           :use ((:instance s14-row-major-digits (r lane) (cols 4) (j 3)))
           :in-theory (e/d (tp-rms tp-block tp-transaction tp-decode tp-args tp-address
                           tp-loop-env tp-product tp-index tp-indices tp-get tp-value)
                          (floor mod))
           :do-not-induct t))))

(local (defthmd s03-the-last-instruction-writes-the-four-clock-reference-lane-value
  (let* ((block (cadddr (tp-rms :final :x 64 0 pos)))
         (index (* 4 lane))
         (before (s14-reference-span 3 index block ram rom tape))
         (tx (tp-transaction (tp-decode block (+ index 3)) before rom tape)))
    (implies (natp lane)
      (equal (nth 3 tx)
             (tp-read (list :n lane) (s14-reference-span 4 index block ram rom tape) rom tape))))
  :hints (("Goal"
           :use (s03-the-reference-saturation-transaction-targets-its-own-lane
                 (:instance s03-the-reference-saturation-transaction-targets-its-own-lane
                            (ram (s14-reference-span 3 (* 4 lane) (cadddr (tp-rms :final :x 64 0 pos)) ram rom tape)))
                 (:instance s14-reference-span-split (n 3) (m 1) (i (* 4 lane))
                            (block (cadddr (tp-rms :final :x 64 0 pos)))))
           :expand ((:free (addr block before) (s14-reference-span 1 addr block before rom tape))
                    (:free (addr block before) (s14-reference-span 0 addr block before rom tape)))
           :in-theory (e/d (s14-scratch-read-after-real-m1-write) (tp-rms tp-value))
           :do-not-induct t))))

(local (defthmd s03-the-complete-gain-block-agrees-with-its-own-four-clock-lane
  (let* ((block (cadddr (tp-rms :final :x 64 0 pos)))
         (start (* 4 lane))
         (early (s14-reference-span start 0 block ram rom tape)))
    (implies (and (natp lane) (< lane 64))
      (equal (tp-read (list :n lane) (tp-run-block (tp-count block) block ram rom tape) rom tape)
             (tp-read (list :n lane) (s14-reference-span 4 start block early rom tape) rom tape))))
  :hints (("Goal"
           :use ((:instance s14-real-rms-gain-block-produces-64-a16-reference-coordinates
                            (gain :final) (ell 0) (q lane))
                 (:instance s14-rms-final-row-order-matches-reference-block
                            (gain :final) (ell 0) (i 0) (n lane))
                 (:instance s14-rms-all-gained-rows-are-disjoint
                            (gain :final) (ell 0) (i 0) (n lane) (q lane))
                 (:instance s14-rms-normalized-coordinate-and-preserved-inputs
                            (gain :final) (ell 0) (i lane) (q lane)
                            (ram (s14-reference-span (* 4 lane) 0 (cadddr (tp-rms :final :x 64 0 pos)) ram rom tape))))
           :in-theory (disable tp-rms tp-count s14-rms-populate-rows s14-rms-gained-coordinate)
           :do-not-induct t))))

(local (defthmd s03-the-complete-final-normalization-plan-ends-with-the-gain-block
  (let* ((plan (tp-rms :final :x 64 0 pos)) (last-block (cadddr plan)))
    (equal (tp-run-plan plan ram rom tape)
           (tp-run-block (tp-count last-block) last-block (tp-run-plan (take 3 plan) ram rom tape) rom tape)))
  :hints (("Goal"
           :use ((:instance m5d-run-plan-append (a (take 3 (tp-rms :final :x 64 0 pos)))
                            (b (list (cadddr (tp-rms :final :x 64 0 pos))))))
           :expand ((:free (block prior) (tp-run-plan (list block) prior rom tape))
                    (:free (prior) (tp-run-plan nil prior rom tape)))
           :in-theory (enable tp-rms tp-block take)
           :do-not-induct t))))

(local (defthmd s03-the-last-reference-tape-position-is-natural
  (implies (consp tape)
    (and (natp (1- (len tape))) (equal (1+ (1- (len tape))) (len tape))))
  :hints (("Goal" :in-theory (enable len natp)))))

(defthm stories260k-fit03-the-reference-pc97-retirement-value-is-the-corresponding-completed-final-normalization-word
  (let* ((pos (1- (len tape)))
         (plan (tp-rms :final :x 64 0 pos))
         (finished (tp-run-plan plan (s03-fresh-model-before-final-normalization rom tape) rom tape))
         (tx (s03-reference-final-normalization-retirement lane rom tape)))
    (implies (and (consp tape) (natp lane) (< lane 64))
      (and (equal (car tx) :sat) (equal (nth 2 tx) (list :n lane))
           (equal (nth 3 tx) (tp-read (list :n lane) finished rom tape)))))
  :hints (("Goal"
           :use (s03-the-last-reference-tape-position-is-natural
                 (:instance s03-final-normalization-retirement-is-the-fourth-word-of-the-gain-row
                            (pos (1- (len tape))))
                 (:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
                            (pc 97) (ell 0) (pos (1- (len tape)))
                            (index (m5d-pc-index 97 0 (1- (len tape)) lane 0 0)))
                 (:instance s14-reference-span-split
                            (n (* 4 lane)) (m 3) (i 0)
                            (block (cadddr (tp-rms :final :x 64 0 (1- (len tape)))))
                            (ram (tp-run-plan (take 3 (tp-rms :final :x 64 0 (1- (len tape))))
                                              (s03-fresh-model-before-final-normalization rom tape) rom tape)))
                 (:instance s03-the-last-instruction-writes-the-four-clock-reference-lane-value
                            (pos (1- (len tape)))
                            (ram (s14-reference-span (* 4 lane) 0 (cadddr (tp-rms :final :x 64 0 (1- (len tape))))
                                   (tp-run-plan (take 3 (tp-rms :final :x 64 0 (1- (len tape))))
                                                (s03-fresh-model-before-final-normalization rom tape) rom tape) rom tape)))
                 (:instance s03-the-complete-gain-block-agrees-with-its-own-four-clock-lane
                            (pos (1- (len tape)))
                            (ram (tp-run-plan (take 3 (tp-rms :final :x 64 0 (1- (len tape))))
                                              (s03-fresh-model-before-final-normalization rom tape) rom tape)))
                 (:instance s03-the-complete-final-normalization-plan-ends-with-the-gain-block
                            (pos (1- (len tape))) (ram (s03-fresh-model-before-final-normalization rom tape)))
                 (:instance s03-the-reference-saturation-transaction-targets-its-own-lane
                            (pos (1- (len tape)))
                            (ram (m5d-computational-prefix-at-site 97 (m5d-pc-index 97 0 (1- (len tape)) lane 0 0)
                                                                   0 (1- (len tape)) rom tape))))
           :in-theory (e/d (s03-reference-final-normalization-retirement s03-fresh-model-before-final-normalization)
                           (s14-run-token-prefix len tp-rms tp-count take m5d-pc-index m5d-source-block m5d-region-blocks m5d-layout))
           :do-not-induct t))
  :rule-classes nil)
