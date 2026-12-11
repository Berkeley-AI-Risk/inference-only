(in-package "SV")
(include-book "source-sampled-sampler-numeric-relation"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-numeric-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-row-pins"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-total-word"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-sampler-pinned-numeric-bounds"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-mass-and-cdf-words-bounded-by-q30-fit-their-register-fields
  (implies (and (natp word) (<= word #x40000000))
    (unsigned-byte-p 31 word))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(local (defthmd s03-the-numeric-bank-step-aligns-the-saved-row-register-index
  (equal (nth 1 saved) (cadr saved))
  :hints (("Goal" :in-theory (enable nth)))))

(make-event
  (b* ((env '(s03-source-edge-environment prior pins common))
       (clock `(s03-work-edge ,env))
       (pre `(mv-nth 1 ,clock))
       (next `(s03-service-sampler-state (mv-nth 0 ,clock)))
       (saved '(s03-service-sampler-state prior))
       (ref '(mv-nth 0 (acl2::ts-cycle pins edge rom sampled))))
    `(defthmd stories260k-fit03-a-related-released-sampling-pin-preserves-the-numeric-banks-maximum-and-total
       (implies (and (equal (car pins) 1) (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled))
                     (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                     (s03-source-isolated-sampler-controls-p (s03-measured-paths *s03-sampler-service-paths* ,pre))
                     (s03-sampled-numeric-timing-cut-ready-p ,saved)
                     (acl2::s03-reference-sampler-timing-ready-p sampled)
                     (equal (s03-saved-local-sampler-clock-budget ,saved)
                            (acl2::s03-reference-sampler-clocks-left sampled))
                     (s03-sampler-numeric-registers-match-p ,saved sampled))
         (and (s03-packed-sampler-rows-match-reference-p (nth 4 ,next) ,ref)
              (acl2::s03-reference-sampler-bank-bounds-p ,ref)
              (acl2::s03-reference-sampler-mass-accumulator-bounded-p ,ref)
              (acl2::s03-reference-sampler-cdf-accumulator-bounded-p ,ref)
              (signed-byte-p 40 (acl2::tp-get :maximum ,ref))
              (equal (nth 3 ,next) (loghead 40 (acl2::tp-get :maximum ,ref)))
              (equal (nth 7 ,next) (acl2::tp-get :total ,ref))))
       :hints (("Goal"
                :use (stories260k-fit03-an-active-physical-sampler-clock-with-inactive-writes-is-the-local-data-step
                      stories260k-fit03-a-released-related-mass-store-keeps-the-rtl-and-reference-totals-equal
                      stories260k-fit03-the-related-physical-scratch-row-bank-is-preserved-by-the-actual-sampler-pin
                      s03-the-released-reference-sampler-pin-retains-the-maximum-and-unused-numeric-fields
                      (:instance s03-the-active-local-sampler-retains-the-maximum-and-the-numeric-fields-its-phase-does-not-update
                                 (saved ,saved))
                      (:instance s03-mass-and-cdf-words-bounded-by-q30-fit-their-register-fields
                                 (word (acl2::tp-get :mass sampled)))
                      (:instance stories260k-fit03-synchronized-sampler-budgets-identify-the-same-active-phase-and-live-coordinates
                                 (saved ,saved))
                      (:instance acl2::s03-the-released-reference-pin-preserves-the-bank-and-accumulator-bounds-during-sampling
                                 (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::sampled sampled))
                      (:instance acl2::s03-the-related-reference-accumulator-bounds-imply-the-exact-physical-widths
                                 (acl2::sampled sampled)))
                :in-theory (union-theories '(s03-sampler-numeric-registers-match-p
                                             s03-numeric-reference-sampler-phase
                                             s03-sampled-numeric-timing-cut-ready-p acl2::s03-reference-sampler-timing-ready-p
                                             s03-the-numeric-bank-step-aligns-the-saved-row-register-index
                                             member-equal (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
