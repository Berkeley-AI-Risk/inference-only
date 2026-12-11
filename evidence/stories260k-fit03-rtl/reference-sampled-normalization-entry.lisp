(in-package "ACL2")
(include-book "reference-sampled-head-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-pc-ninety-is-the-first-block-of-final-normalization
  (equal (car (m5d-layout 90)) 0)
  :hints (("Goal" :in-theory (union-theories '((:e m5d-layout)) (theory 'minimal-theory))))))

(local (defthmd s03-a-nonempty-tape-has-a-natural-final-normalization-position
  (implies (consp tape)
    (and (natp (1- (len tape))) (equal (1+ (1- (len tape))) (len tape))))
  :hints (("Goal" :in-theory (enable len natp)))))

(defthmd stories260k-fit03-the-fitted-reference-prefix-at-final-normalization-entry-is-the-fresh-activation-state
  (implies (consp tape)
    (equal (m5d-computational-prefix-at-site 90 0 ell (1- (len tape)) rom tape)
           (s03-fresh-model-before-final-normalization rom tape)))
  :hints (("Goal"
           :use (s03-pc-ninety-is-the-first-block-of-final-normalization
                 s03-a-nonempty-tape-has-a-natural-final-normalization-position
                 (:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
                            (pc 90) (index 0) (pos (1- (len tape)))))
           :in-theory (e/d (s03-fresh-model-before-final-normalization s14-reference-span take tp-run-plan)
                           (m5d-computational-prefix-at-site m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
                            m5d-region-blocks m5d-layout m5d-source-block tp-rms s14-run-token-prefix))
           :do-not-induct t)))
