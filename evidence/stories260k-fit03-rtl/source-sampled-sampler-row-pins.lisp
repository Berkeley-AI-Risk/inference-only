(in-package "SV")
(include-book "source-sampled-sampler-row-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-live-sampler-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-sampler-transport"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-a-reference-state-with-the-same-rows-has-the-same-physical-array-relation
  (implies (and (equal (acl2::tp-get :rows after) (acl2::tp-get :rows before))
                (s03-packed-sampler-rows-match-reference-p packed before))
    (s03-packed-sampler-rows-match-reference-p packed after))
  :hints (("Goal"
           :use ((:instance s03-packed-sampler-rows-match-reference-p-necc
                            (sampled before) (probe (s03-packed-sampler-rows-match-reference-p-witness packed after))))
           :expand ((s03-packed-sampler-rows-match-reference-p packed after))
           :in-theory (union-theories '(acl2::ts-row) (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd stories260k-fit03-the-related-physical-scratch-row-bank-is-preserved-by-the-actual-sampler-pin
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (saved (s03-service-sampler-state prior))
       (phase (car saved))
       (row (acl2::tp-get :row sampled))
       (mass (acl2::tp-get :mass sampled))
       (total (acl2::tp-get :total sampled))
       (reference (mv-nth 0 (acl2::ts-cycle pins edge rom sampled))))
    (implies (and (equal (car pins) 1)
                  (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled))
                  (acl2::tp-get :phase sampled) (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                  (s03-sampled-numeric-timing-cut-ready-p saved)
                  (s03-source-isolated-sampler-controls-p (s03-measured-paths *s03-sampler-service-paths* pre))
                  (equal (equal phase 4) (equal (acl2::tp-get :phase sampled) :sum))
                  (s03-packed-sampler-rows-match-reference-p (nth 4 saved) sampled)
                  (implies (equal phase 4)
                    (and (unsigned-byte-p 9 row) (unsigned-byte-p 31 mass) (unsigned-byte-p 39 total)
                         (equal (nth 1 saved) row) (equal (nth 10 saved) mass) (equal (nth 7 saved) total))))
      (s03-packed-sampler-rows-match-reference-p (nth 4 (s03-service-sampler-state next)) reference)))
  :hints (("Goal"
           :use (stories260k-fit03-an-active-physical-sampler-clock-with-inactive-writes-is-the-local-data-step
                 (:instance stories260k-fit03-the-related-packed-score-and-mass-bank-stays-related-through-each-local-sampler-clock
                            (saved (s03-service-sampler-state prior)))
                 (:instance acl2::s03-the-released-reference-pin-sampler-data-is-the-actual-local-sampler-result
                            (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::s sampled) (acl2::field :rows))
                 (:instance s03-a-reference-state-with-the-same-rows-has-the-same-physical-array-relation
                            (after (mv-nth 0 (acl2::ts-cycle pins edge rom sampled)))
                            (before (mv-nth 0 (acl2::ts-sample-clock rom sampled)))
                            (packed (nth 4 (s03-live-sampler-edge (s03-service-sampler-state prior))))))
           :in-theory (union-theories '(s03-sampled-numeric-timing-cut-ready-p s03-live-sampler-phase-p
                                        (:e member-equal) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
