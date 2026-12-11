(in-package "SV")
(include-book "source-sampled-sampler-numeric-relation"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-numeric-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-preterminal-cdf-successor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-sampler-product-widths"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-the-cdf-row-register-is-field-one
  (equal (nth 1 saved) (cadr saved))
  :hints (("Goal" :in-theory (enable nth)))))

(defthmd stories260k-fit03-related-numeric-registers-supply-the-cdf-operands-on-every-crossing
  (implies (and (s03-sampled-numeric-timing-cut-ready-p saved)
                (acl2::s03-reference-sampler-timing-ready-p sampled)
                (equal (s03-saved-local-sampler-clock-budget saved) (acl2::s03-reference-sampler-clocks-left sampled))
                (s03-sampler-numeric-registers-match-p saved sampled)
                (equal (acl2::tp-get :phase sampled) :cross))
    (s03-saved-cdf-operands-match-p saved sampled))
  :hints (("Goal"
           :use (stories260k-fit03-synchronized-sampler-budgets-identify-the-same-active-phase-and-live-coordinates
                 (:instance acl2::s03-the-related-reference-accumulator-bounds-imply-the-exact-physical-widths
                            (acl2::sampled sampled)))
           :in-theory (union-theories '(s03-sampler-numeric-registers-match-p s03-saved-cdf-operands-match-p
                                        s03-numeric-reference-sampler-phase acl2::s03-reference-sampler-timing-ready-p
                                        s03-the-cdf-row-register-is-field-one
                                        unsigned-byte-p integer-range-p natp
                                        member-equal (:e equal) (:e expt))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(make-event
  (b* ((env '(s03-source-edge-environment prior pins common))
       (clock `(s03-work-edge ,env))
       (pre `(mv-nth 1 ,clock))
       (next `(s03-service-sampler-state (mv-nth 0 ,clock)))
       (saved '(s03-service-sampler-state prior))
       (ref '(mv-nth 0 (acl2::ts-cycle pins edge rom sampled)))
       (phase '(acl2::tp-get :phase sampled))
       (prefix `(acl2::tp-get :prefix ,ref))
       (selected `(acl2::tp-get :selected ,ref))
       (target `(acl2::tp-get :target ,ref)))
    `(defthmd stories260k-fit03-related-nonterminal-cdf-pins-preserve-the-target-and-advance-the-prefix-and-selection
       (implies (and (equal (car pins) 1) (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled))
                     (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                     (s03-source-isolated-sampler-controls-p (s03-measured-paths *s03-sampler-service-paths* ,pre))
                     (s03-sampled-numeric-timing-cut-ready-p ,saved)
                     (acl2::s03-reference-sampler-timing-ready-p sampled)
                     (equal (s03-saved-local-sampler-clock-budget ,saved) (acl2::s03-reference-sampler-clocks-left sampled))
                     (s03-sampler-numeric-registers-match-p ,saved sampled)
                     (member-equal ,phase '(:read-mass :cross))
                     (< 1 (acl2::s03-reference-sampler-clocks-left sampled)))
         (and (unsigned-byte-p 40 ,target) (equal (nth 9 ,next) ,target)
              (unsigned-byte-p 9 ,selected) (equal (nth 2 ,next) ,selected)
              (equal (nth 8 ,next) ,prefix)))
       :hints (("Goal"
                :use (stories260k-fit03-an-active-physical-sampler-clock-with-inactive-writes-is-the-local-data-step
                      (:instance s03-the-active-local-sampler-retains-the-maximum-and-the-numeric-fields-its-phase-does-not-update
                                 (saved ,saved))
                      s03-the-released-reference-sampler-pin-retains-the-maximum-and-unused-numeric-fields
                      (:instance stories260k-fit03-synchronized-sampler-budgets-identify-the-same-active-phase-and-live-coordinates
                                 (saved ,saved))
                      (:instance stories260k-fit03-related-numeric-registers-supply-the-cdf-operands-on-every-crossing
                                 (saved ,saved))
                      stories260k-fit03-a-related-nonterminal-cdf-pin-saves-the-reference-crossing-choice-and-prefix-sum
                      (:instance acl2::s03-a-crossing-clock-with-more-than-one-clock-left-has-not-reached-the-last-row
                                 (acl2::s sampled))
                      (:instance acl2::s03-a-released-nonterminal-reference-cdf-pin-keeps-the-selected-row-in-range
                                 (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::sampled sampled)))
                :in-theory (union-theories '(s03-sampler-numeric-registers-match-p s03-numeric-reference-sampler-phase
                                             s03-sampled-numeric-timing-cut-ready-p acl2::s03-reference-sampler-timing-ready-p
                                             unsigned-byte-p integer-range-p nfix natp member-equal (:e equal) (:e expt))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
