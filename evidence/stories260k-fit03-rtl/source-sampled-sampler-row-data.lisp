(in-package "SV")
(include-book "source-sampled-live-sampler-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-reference-rows"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-cdf-pair"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-sampler-transport"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-row-data-read-aligns-the-packed-register-projection
  (equal (nth 4 saved) (car (cddddr saved)))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s03-row-data-read-projects-the-replacement-word
  (equal (nth 5 (s03-sampler-apply-field-updates *s03-sampler-storage-names* '("phase" "row_data")
                                                 (list phase word) saved))
         word)
  :hints (("Goal"
           :in-theory (union-theories '(s03-sampler-apply-field-updates s03-select-sampler-field-expressions
                                        nth assoc-equal member-equal car-cons cdr-cons
                                        (:e equal) (:e zp) (:e binary-+) (:e endp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-both-local-sampler-read-phases-latch-the-selected-packed-word
  (implies (and (s03-typed-sampler-registers-p saved)
                (member-equal (car saved) '(1 8))
                (unsigned-byte-p 9 (nth 1 saved))
                (s03-sampler-packed-rows-fit-p (nth 4 saved)))
    (equal (nth 5 (s03-live-sampler-edge saved))
           (s03-read-physical-sampler-row (nth 1 saved) (nth 4 saved))))
  :hints (("Goal"
           :use ((:instance s03-live-sampler-read-score-edge
                            (seed 0) (index 0) (score 0) (rom acl2::*s03-packed-sampling-image*))
                 s03-read-mass-edge-replaces-only-phase-and-row-data)
           :in-theory (union-theories '(s03-live-sampler-edge
                                        s03-row-data-read-aligns-the-packed-register-projection
                                        s03-row-data-read-projects-the-replacement-word
                                        member-equal (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-reading-reference-row-data-after-a-state-write
  (equal (acl2::tp-get field (acl2::tp-set key value sampled))
         (if (equal field key) value (acl2::tp-get field sampled)))
  :hints (("Goal"
           :induct (put-assoc-equal key value sampled)
           :in-theory (enable acl2::tp-get acl2::tp-set put-assoc-equal)))))

(defthmd s03-either-reference-sampler-read-pin-latches-the-current-reference-row
  (b* ((row (acl2::tp-get :row sampled))
       (next (mv-nth 0 (acl2::ts-cycle pins edge rom sampled))))
    (implies (and (equal (car pins) 1) (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled))
                  (member-equal (acl2::tp-get :phase sampled) '(:read-score :read-mass))
                  (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                  (unsigned-byte-p 9 row))
      (equal (acl2::tp-get :row-data next) (acl2::ts-row row sampled))))
  :hints (("Goal"
           :use ((:instance acl2::s03-the-released-reference-pin-sampler-data-is-the-actual-local-sampler-result
                            (acl2::s sampled) (acl2::pins pins) (acl2::edge edge) (acl2::rom rom)
                            (acl2::field :row-data)))
           :in-theory (union-theories '(acl2::ts-sample-clock acl2::ts-update
                                        s03-reading-reference-row-data-after-a-state-write
                                        unsigned-byte-p integer-range-p nfix member-equal mv-nth
                                        car-cons cdr-cons (:e equal) (:e expt) (:e endp) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd stories260k-fit03-a-related-score-or-mass-read-pin-latches-the-same-word-in-both-models
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (saved (s03-service-sampler-state prior))
       (row (acl2::tp-get :row sampled))
       (reference (mv-nth 0 (acl2::ts-cycle pins edge rom sampled))))
    (implies (and (equal (car pins) 1) (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled))
                  (member-equal (acl2::tp-get :phase sampled) '(:read-score :read-mass))
                  (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                  (s03-sampled-numeric-timing-cut-ready-p saved)
                  (s03-source-isolated-sampler-controls-p (s03-measured-paths *s03-sampler-service-paths* pre))
                  (member-equal (car saved) '(1 8)) (equal (nth 1 saved) row)
                  (unsigned-byte-p 9 row) (s03-sampler-packed-rows-fit-p (nth 4 saved))
                  (s03-packed-sampler-rows-match-reference-p (nth 4 saved) sampled))
      (equal (nth 5 (s03-service-sampler-state next))
             (loghead 40 (acl2::tp-get :row-data reference)))))
  :hints (("Goal"
           :use (stories260k-fit03-an-active-physical-sampler-clock-with-inactive-writes-is-the-local-data-step
                 (:instance s03-both-local-sampler-read-phases-latch-the-selected-packed-word
                            (saved (s03-service-sampler-state prior)))
                 (:instance s03-packed-sampler-rows-match-reference-p-necc
                            (probe (acl2::tp-get :row sampled)) (packed (nth 4 (s03-service-sampler-state prior))))
                 s03-either-reference-sampler-read-pin-latches-the-current-reference-row)
           :in-theory (union-theories '(s03-sampled-numeric-timing-cut-ready-p (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
