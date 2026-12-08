(in-package "ACL2")

(include-book "source-model-attention-cache-widths" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-fitted-attention-score-widths/reference-fitted-attention-score-widths" :dir :fit14-source-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "stage-47/reached-product-projection/reached-product-projection" :dir :fit14-model-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthmd s260-the-score-clear-and-dot-blocks-frame-the-query-bank
  (and (s14-plan-does-not-write-bank (take 2 (cdr (tp-attend ell pos))) :q)
       (s14-body-does-not-write-bank (cadr (m5d-source-block 43 ell pos)) :q))
  :hints (("Goal" :in-theory (enable m5d-source-block m5d-layout m5d-local-blocks m5d-source-region
                                    m5d-region-blocks tp-layer tp-project tp-rms tp-rope tp-attend tp-block
                                    s14-plan-does-not-write-bank s14-body-does-not-write-bank take nth nthcdr)
           :do-not-induct t)))

(defthmd s260-the-score-product-prefix-starts-with-the-reached-query
  (implies (natp pos)
    (equal (tp-read (list :q lane) (m5d-computational-prefix-at-site 43 index ell pos rom tape) rom tape)
           (tp-read (list :q lane) (s14-layer-after-kv ell pos (s14-reset-layer-entry pos ell rom tape) rom tape) rom tape)))
  :hints (("Goal" :use
            ((:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region (pc 43))
             (:instance s260-cache-width-attention-block-is-after-ingest-and-has-no-cache-write (pc 43) (bank :kc))
             s260-the-score-clear-and-dot-blocks-frame-the-query-bank
             (:instance m5dp-every-prefix-of-a-bank-preserving-original-block-preserves-the-bank
               (bank :q) (q lane) (i 0) (n index) (block (m5d-source-block 43 ell pos))
               (ram (tp-run-plan (take 2 (cdr (tp-attend ell pos)))
                     (s14-layer-after-kv ell pos (s14-reset-layer-entry pos ell rom tape) rom tape) rom tape)))
             (:instance s14-any-unwritten-array-survives-a-real-m1-plan
               (addr (list :q lane)) (plan (take 2 (cdr (tp-attend ell pos))))
               (ram (s14-layer-after-kv ell pos (s14-reset-layer-entry pos ell rom tape) rom tape))))
           :expand ((:free (b p r) (tp-run-plan (cons b p) r rom tape))
                    (:free (r) (tp-run-plan nil r rom tape)))
           :in-theory (e/d (s14-layer-after-kv s14-layer-before-kv m5d-run-plan-append s14-cache-bank-p)
                           (tp-layer tp-attend tp-run-plan tp-run-block tp-read tp-count
                            s14-reference-span s14-reset-layer-entry m5d-source-block m5d-region-blocks take))
           :do-not-induct t)))

(defthmd s260-the-kv-ingest-block-has-no-query-destination
  (s14-body-does-not-write-bank (cadr (car (tp-attend ell pos))) :q)
  :hints (("Goal" :in-theory (union-theories
              '(tp-attend tp-block (:e s14-body-does-not-write-bank) car-cons cdr-cons)
              (theory 'minimal-theory)))))

(defthmd s260-ingesting-the-kv-cache-does-not-change-the-query
  (equal (tp-read (list :q lane) (s14-layer-after-kv ell pos ram rom tape) rom tape)
         (tp-read (list :q lane) (s14-layer-before-kv ell pos ram rom tape) rom tape))
  :hints (("Goal" :use
           (s260-the-kv-ingest-block-has-no-query-destination
            (:instance s14-any-unwritten-array-survives-an-entire-m1-block
              (addr (list :q lane)) (block (car (tp-attend ell pos)))
              (n (tp-count (car (tp-attend ell pos))))
              (ram (s14-layer-before-kv ell pos ram rom tape))))
           :in-theory (union-theories '(s14-layer-after-kv car-cons cdr-cons member-eq (:e member-equal) (:e equal))
                                     (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s260-a-live-head-and-lane-select-a-query-coordinate
  (implies (and (natp i) (< i 8) (natp k) (< k 8))
           (and (natp (+ (* 8 i) k)) (< (+ (* 8 i) k) 64))))

(defthmd s260-a-reached-score-product-has-a-signed16-query-and-signed40-partial-score
  (b* ((ram (m5d-computational-prefix-at-site 43 (m5d-pc-index 43 ell pos i j k) ell pos rom tape)))
    (implies (m5d-live-coordinate-p 43 age i j k ell pos limit)
        (and (signed-byte-p 40 (tp-read (list :score i j) ram rom tape))
             (signed-byte-p 16 (tp-read (list :q (+ (* 8 i) k)) ram rom tape)))))
  :hints (("Goal" :use
            ((:instance m5d-live-score-readers-use-the-selected-head-time-and-dot-coordinate (pc 43))
             m5d-live-pc43-original-score-read-fits-its-fitted-signed40-lane
             (:instance s260-the-score-product-prefix-starts-with-the-reached-query
               (index (m5d-pc-index 43 ell pos i j k)) (lane (+ (* 8 i) k)))
             (:instance s260-ingesting-the-kv-cache-does-not-change-the-query
               (lane (+ (* 8 i) k)) (ram (s14-reset-layer-entry pos ell rom tape)))
             s260-a-live-head-and-lane-select-a-query-coordinate
             (:instance s14-all-query-and-cache-source-ports-are-a16-after-the-real-layer-prefix
               (i (+ (* 8 i) k)) (ram (s14-reset-layer-entry pos ell rom tape))))
           :in-theory (union-theories '((:e equal) (:e member-equal) member-equal)
                                     (theory 'minimal-theory))
           :do-not-induct t)))
