(in-package "ACL2")
(include-book "reference-fitted-region-prefix" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "trained-swiglu" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom)
   s14-reference-span tp-run-plan tp-count tp-decode tp-read (tau-system))))

(local
 (defthmd m5d-pc82-is-the-eighth-operation-of-the-current-original-swiglu-row
  (and (equal (m5d-pc-index 82 ell pos i 0 0) (+ 7 (* 9 i)))
       (equal (m5d-source-block 82 ell pos) (s14-swiglu-block ell pos)))
  :hints (("Goal" :in-theory
      (enable m5d-pc-index m5d-flat-index m5d-pc-dim m5d-source-block
              m5d-within-block m5d-body-width m5d-layout m5d-local-blocks
              m5d-region-blocks m5d-source-region tp-layer tp-rms tp-project
              tp-rope tp-attend tp-block s14-swiglu-block nth nthcdr)
      :do-not-induct t))))

(defthmd m5d-original-reached-swiglu-divider-gets-a-strictly-positive-denominator
  (implies (and (natp i) (< i 172) (natp pos))
    (let* ((rom (stories260k-fixed-rom)) (ix (m5d-pc-index 82 ell pos i 0 0))
           (ram (m5d-computational-prefix-at-site 82 ix ell pos rom tape)))
      (and (posp (tp-read '(:a) ram rom tape))
           (signed-byte-p 41 (tp-read '(:a) ram rom tape)))))
  :hints (("Goal"
   :use (m5d-pc82-is-the-eighth-operation-of-the-current-original-swiglu-row
      (:instance s14-reference-span-split
                  (m 7) (n (* 9 i)) (i 0) (block (s14-swiglu-block ell pos))
                  (ram (tp-run-plan (m5d-prior-clock-blocks 82 ell pos) nil (stories260k-fixed-rom) tape))
                  (rom (stories260k-fixed-rom)))
      (:instance s14-every-trained-swiglu-divisor-is-positive-from-arbitrary-ram
                  (ram (s14-reference-span (* 9 i) 0 (s14-swiglu-block ell pos)
                       (tp-run-plan (m5d-prior-clock-blocks 82 ell pos) nil (stories260k-fixed-rom) tape)
                       (stories260k-fixed-rom) tape))))
   :in-theory (e/d (m5d-computational-prefix-at-site)
                (m5d-pc-index m5d-source-block s14-swiglu-block s14-reference-span
                 s14-reference-span-split m5d-prior-clock-blocks signed-byte-p))
   :do-not-induct t)))
