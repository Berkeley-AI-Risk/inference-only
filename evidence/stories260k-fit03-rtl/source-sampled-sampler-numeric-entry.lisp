(in-package "SV")
(include-book "source-sampled-sampler-numeric-relation"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-entry-rows"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-first-sampling-clock-has-the-full-3138-clock-budget-on-both-models
  (implies (and (s03-local-sampling-entry-p scores saved)
                (equal (acl2::tp-get :phase sampled) :read-score)
                (equal (acl2::tp-get :row sampled) 0))
    (and (s03-sampled-numeric-timing-cut-ready-p saved)
         (acl2::s03-reference-sampler-timing-ready-p sampled)
         (equal (s03-saved-local-sampler-clock-budget saved) 3138)
         (equal (acl2::s03-reference-sampler-clocks-left sampled) 3138)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-local-sampling-entry-p s03-local-mass-pass-ready-p
                                        s03-sampled-numeric-timing-cut-ready-p s03-live-sampler-phase-p
                                        s03-saved-local-sampler-clock-budget s03-sampler-clocks-left
                                        acl2::s03-reference-sampler-timing-ready-p acl2::s03-reference-sampler-clocks-left
                                        member-equal nth (:e nth) (:e nfix) (:e natp) (:e zp) (:e binary-+) (:e binary-*)
                                        (:e unary--) (:e <) (:e unsigned-byte-p) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd stories260k-fit03-a-prepared-sampler-with-the-reference-scores-maximum-and-generator-starts-in-the-numeric-relation
  (implies (and (s03-local-sampling-entry-p scores saved)
                (equal (acl2::tp-get :phase sampled) :read-score)
                (equal (acl2::tp-get :row sampled) 0) (equal (acl2::tp-get :total sampled) 0)
                (s03-packed-sampler-rows-match-reference-p (nth 4 saved) sampled)
                (acl2::s03-reference-sampler-bank-bounds-p sampled)
                (signed-byte-p 40 (acl2::tp-get :maximum sampled))
                (equal (nth 3 saved) (loghead 40 (acl2::tp-get :maximum sampled)))
                (equal (acl2::tp-get :rng sampled) (list (nth 13 saved) (nth 14 saved))))
    (and (s03-sampler-numeric-registers-match-p saved sampled)
         (s03-sampled-numeric-timing-cut-ready-p saved)
         (acl2::s03-reference-sampler-timing-ready-p sampled)
         (equal (s03-saved-local-sampler-clock-budget saved) 3138)
         (equal (acl2::s03-reference-sampler-clocks-left sampled) 3138)))
  :hints (("Goal"
           :use (s03-the-first-sampling-clock-has-the-full-3138-clock-budget-on-both-models)
           :in-theory (union-theories '(s03-sampler-numeric-registers-match-p s03-local-sampling-entry-p
                                        acl2::s03-reference-sampler-mass-accumulator-bounded-p
                                        acl2::s03-reference-sampler-cdf-accumulator-bounded-p
                                        member-equal (:e nfix) (:e natp) (:e <) (:e binary-*)
                                        (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
