(in-package "ACL2")
(include-book "reference-fitted-region-prefix" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reached-attention" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom)
                  s14-reference-span tp-run-plan tp-count tp-decode tp-read
                  s14-reached-probability-entry s14-reset-layer-entry (tau-system))))

(defund m5d-attention-division-block (ell pos) (nth 8 (tp-attend ell pos)))

(local
 (defthmd m5d-pc52-has-all-eight-earlier-attention-blocks-as-its-region-prefix
  (and (equal (m5d-source-block 52 ell pos) (m5d-attention-division-block ell pos))
       (equal (take (car (m5d-layout 52)) (m5d-region-blocks 52 ell pos))
              (append (take 15 (tp-layer ell pos)) (take 8 (tp-attend ell pos)))))
  :hints (("Goal" :in-theory (enable m5d-source-block m5d-attention-division-block
                   m5d-layout m5d-local-blocks m5d-region-blocks m5d-source-region
                   tp-layer tp-rms tp-project tp-rope tp-attend tp-block nth nthcdr take)
                   :do-not-induct t))))

(local
 (defthmd m5d-first-eight-attention-blocks-are-the-five-probability-blocks-and-three-following
  (equal (tp-run-plan (take 8 (tp-attend ell pos)) init rom tape)
         (s14-attention-score-suffix-state 3 ell pos
           (s14-attention-before-prob ell pos init rom tape) rom tape))
  :hints (("Goal" :in-theory (e/d (tp-attend tp-block s14-attention-before-prob
                   s14-attention-score-suffix-state tp-run-plan nth take)
                  (tp-count tp-run-block s14-reference-span-is-the-m1-block-suffix))
    :expand ((:free (x) (s14-attention-score-suffix-state 3 ell pos x rom tape))
             (:free (x) (s14-attention-score-suffix-state 2 ell pos x rom tape))
             (:free (x) (s14-attention-score-suffix-state 1 ell pos x rom tape))
             (:free (x) (s14-attention-score-suffix-state 0 ell pos x rom tape)))
    :do-not-induct t))))

(defthmd m5d-pc52-starts-at-the-proved-attention-division-prefix
  (implies (natp pos)
    (equal (m5d-computational-prefix-at-site 52 index ell pos rom tape)
           (s14-reference-span index 0 (m5d-attention-division-block ell pos)
              (s14-attention-score-suffix-state 3 ell pos
                 (s14-reached-probability-entry ell pos rom tape) rom tape) rom tape)))
  :hints (("Goal"
    :use ((:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region (pc 52))
          m5d-pc52-has-all-eight-earlier-attention-blocks-as-its-region-prefix)
    :in-theory (e/d (s14-reached-probability-entry s14-reached-attention-entry
             s14-layer-before-kv m5d-run-plan-append
             m5d-first-eight-attention-blocks-are-the-five-probability-blocks-and-three-following)
          (m5d-source-block m5d-region-blocks m5d-layout tp-attend tp-layer take
            s14-attention-before-prob s14-attention-score-suffix-state))
    :do-not-induct t)))

(local
 (defthmd m5d-attention-division-only-writes-its-actual-output-bank
   (equal (car (nth 2 (tp-transaction (tp-decode (m5d-attention-division-block ell pos) index)
                                     ram rom tape))) :att)
   :hints (("Goal" :in-theory
             (e/d (m5d-attention-division-block tp-attend tp-block tp-product tp-decode
                   tp-transaction tp-loop-env tp-args tp-address tp-index tp-indices)
                  (tp-read))
             :do-not-induct t))))

(local
 (defthmd m5d-attention-divider-preserves-every-head-sum-through-its-partial-row
   (equal (tp-read (list :sum h)
            (s14-reference-span n index (m5d-attention-division-block ell pos) ram rom tape)
            rom tape)
          (tp-read (list :sum h) ram rom tape))
   :hints (("Goal" :induct (s14-reference-span n index (m5d-attention-division-block ell pos) ram rom tape)
      :in-theory (e/d (s14-reference-span s14-read-an-indexed-bank-survives-different-bank-write
                       m5d-attention-division-only-writes-its-actual-output-bank)
                      (m5d-attention-division-block tp-transaction tp-write tp-read))))))

(defthmd m5d-original-reached-attention-divider-gets-a-strictly-positive-denominator
 (implies (and (natp pos) (< pos 128) (natp ell) (< ell 5) (natp h) (< h 8))
    (let* ((rom (stories260k-fixed-rom))
           (state (m5d-computational-prefix-at-site 52 index ell pos rom tape))
           (sum (tp-read (list :sum h) state rom tape)))
      (and (posp sum) (signed-byte-p 40 sum))))
 :hints (("Goal"
    :use ((:instance s14-trained-attention-div-and-output-widths-from-reset-no-data-premises (k 0))
          (:instance m5d-pc52-starts-at-the-proved-attention-division-prefix (rom (stories260k-fixed-rom))))
    :in-theory (e/d (m5d-attention-divider-preserves-every-head-sum-through-its-partial-row)
           (s14-attention-score-suffix-state s14-reached-probability-entry
            s14-reached-attention-entry tp-read tp-attend signed-byte-p))
    :do-not-induct t)))
