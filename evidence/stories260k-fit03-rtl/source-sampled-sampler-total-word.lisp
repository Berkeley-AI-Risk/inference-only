(in-package "SV")
(include-book "source-sampler-reference-sum-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-active-run"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-sampler-accumulator-bounds"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-mass-sum-field-projection-after-a-reference-field-update
  (equal (acl2::tp-get field (acl2::tp-set key value sampled))
         (if (equal field key) value (acl2::tp-get field sampled)))
  :hints (("Goal"
           :induct (put-assoc-equal key value sampled)
           :in-theory (enable acl2::tp-get acl2::tp-set put-assoc-equal)))))

(defthmd s03-the-released-reference-mass-store-pin-adds-its-mass-to-the-running-total
  (b* ((mass (acl2::tp-get :mass sampled))
       (total (acl2::tp-get :total sampled))
       (next (mv-nth 0 (acl2::ts-cycle pins edge rom sampled))))
    (implies (and (equal (car pins) 1) (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled))
                  (equal (acl2::tp-get :phase sampled) :sum)
                  (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                  (natp mass) (natp total))
      (equal (acl2::tp-get :total next) (+ total mass))))
  :hints (("Goal"
           :use ((:instance acl2::s03-the-released-reference-pin-sampler-data-is-the-actual-local-sampler-result
                            (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::s sampled) (acl2::field :total)))
           :in-theory (union-theories '(acl2::ts-sample-clock acl2::ts-update nfix natp
                                        s03-mass-sum-field-projection-after-a-reference-field-update
                                        member-equal mv-nth car-cons cdr-cons
                                        (:e equal) (:e endp) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(make-event
  (b* ((env '(s03-source-edge-environment prior pins common))
       (clock `(s03-work-edge ,env))
       (inputs `(s03-measured-paths *s03-sampler-service-paths* (mv-nth 1 ,clock))))
    `(defthmd stories260k-fit03-a-released-related-mass-store-keeps-the-rtl-and-reference-totals-equal
       (b* ((row (acl2::tp-get :row sampled))
            (mass (acl2::tp-get :mass sampled))
            (total (acl2::tp-get :total sampled))
            (saved (s03-service-sampler-state prior))
            (reference (mv-nth 0 (acl2::ts-cycle pins edge rom sampled))))
         (implies (and (equal (car pins) 1) (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled))
                       (equal (acl2::tp-get :phase sampled) :sum)
                       (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                       (s03-source-isolated-sampler-controls-p ,inputs)
                       (equal (car saved) 4) (equal (nth 1 saved) row) (equal (nth 10 saved) mass)
                       (unsigned-byte-p 31 mass) (equal (nth 7 saved) total)
                       (acl2::s03-reference-sampler-timing-ready-p sampled)
                       (acl2::s03-reference-sampler-mass-accumulator-bounded-p sampled))
           (equal (nth 7 (s03-service-sampler-state (mv-nth 0 ,clock))) (acl2::tp-get :total reference))))
       :hints (("Goal"
                :use (s03-the-released-reference-mass-store-pin-adds-its-mass-to-the-running-total
                      (:instance acl2::s03-the-related-reference-accumulator-bounds-imply-the-exact-physical-widths
                                 (acl2::sampled sampled))
                      (:instance s03-observed-sampler-mass-store-and-add-match-the-reference-clock-in-order
                                 (seed (nth 3 ,inputs)) (index (nth 5 ,inputs)) (payload (nth 6 ,inputs))))
                :in-theory (union-theories '(s03-source-isolated-sampler-controls-p
                                             acl2::s03-reference-sampler-timing-ready-p
                                             acl2::s03-reference-sampler-cdf-accumulator-bounded-p
                                             unsigned-byte-p integer-range-p natp
                                             member-equal (:e expt) (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
