(in-package "ACL2")
(include-book "reference-fitted-transaction" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "cache-plan-range" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable tp-position tp-layer tp-head tp-layers tp-decode tp-run-plan tp-run-block
                           (:e tp-run-plan) m5d-layout s14-reference-span
                           m5d-computational-prefix-at-site (tau-system))))

(local
 (defthmd m5d-positions-are-the-numerical-token-prefix-plan
   (implies (integerp pos)
     (equal (m5d-positions pos n) (s14-token-prefix-plan n pos)))
   :hints (("Goal" :induct (m5d-positions pos n)
     :in-theory (enable m5d-positions s14-token-prefix-plan)))))

(local
 (defthmd m5d-earlier-layer-blocks-are-the-numerical-layer-prefix-plan
   (implies (integerp total)
      (equal (m5d-earlier-layer-blocks n total pos)
             (s14-layer-prefix-plan n (- 5 total) pos)))
   :hints (("Goal" :induct (m5d-earlier-layer-blocks n total pos)
     :in-theory (enable m5d-earlier-layer-blocks s14-layer-prefix-plan)))))

(defthmd m5d-the-complete-regions-at-the-physical-site-give-the-trained-reference-state
  (implies (natp pos)
     (equal (tp-run-plan (m5d-previous-regions pc ell pos) nil rom tape)
            (cond ((< pc 2) (s14-run-token-prefix pos 0 nil rom tape))
                  ((< pc 90) (s14-reset-layer-entry pos ell rom tape))
                  (t (s14-run-token-prefix (1+ pos) 0 nil rom tape)))))
  :hints (("Goal"
    :in-theory (e/d (m5d-previous-regions m5d-run-plan-append m5d-prefix-blocks
              m5d-positions-are-the-numerical-token-prefix-plan
              m5d-earlier-layer-blocks-are-the-numerical-layer-prefix-plan
              s14-executing-a-token-prefix-matches-the-reference-plan
              s14-executing-a-layer-prefix-matches-the-reference-plan s14-reset-layer-entry)
             (m5d-positions m5d-earlier-layer-blocks s14-layer-prefix-plan s14-token-prefix-plan
              s14-run-token-prefix s14-run-layer-prefix take))
    :do-not-induct t)))

(defthmd m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
  (implies (and (natp pc) (< pc 104) (natp pos))
   (let* ((entry (cond ((< pc 2) (s14-run-token-prefix pos 0 nil rom tape))
                        ((< pc 90) (s14-reset-layer-entry pos ell rom tape))
                        (t (s14-run-token-prefix (1+ pos) 0 nil rom tape))))
          (prior-blocks (take (car (m5d-layout pc)) (m5d-region-blocks pc ell pos))))
    (equal (m5d-computational-prefix-at-site pc index ell pos rom tape)
           (s14-reference-span index 0 (m5d-source-block pc ell pos)
               (tp-run-plan prior-blocks entry rom tape) rom tape))))
  :hints (("Goal" :use (m5d-the-complete-regions-at-the-physical-site-give-the-trained-reference-state)
    :in-theory (e/d (m5d-computational-prefix-at-site m5d-prior-clock-blocks m5d-run-plan-append)
        (m5d-region-blocks m5d-source-block m5d-previous-regions s14-run-token-prefix s14-reset-layer-entry
         s14-run-layer-prefix take))
    :do-not-induct t)))
