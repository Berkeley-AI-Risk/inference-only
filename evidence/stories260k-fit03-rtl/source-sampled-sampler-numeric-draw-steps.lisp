(in-package "SV")
(include-book "source-sampled-sampler-numeric-relation"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-draw-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-product-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-sampler-product-widths"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-the-product-input-row-is-saved-field-one
  (equal (nth 1 saved) (cadr saved))
  :hints (("Goal" :in-theory (enable nth)))))

(make-event
  (b* ((env '(s03-source-edge-environment prior pins common))
       (clock `(s03-work-edge ,env))
       (pre `(mv-nth 1 ,clock))
       (next `(s03-service-sampler-state (mv-nth 0 ,clock)))
       (saved '(s03-service-sampler-state prior))
       (ref '(mv-nth 0 (acl2::ts-cycle pins edge rom sampled)))
       (phase '(acl2::tp-get :phase sampled))
       (index '(acl2::tp-get :bit-index sampled))
       (base `((equal (car pins) 1) (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled))
               (not (acl2::s03-sampled-reference-receives-clear-p sampled))
               (s03-source-isolated-sampler-controls-p (s03-measured-paths *s03-sampler-service-paths* ,pre))
               (s03-sampled-numeric-timing-cut-ready-p ,saved)
               (acl2::s03-reference-sampler-timing-ready-p sampled)
               (equal (s03-saved-local-sampler-clock-budget ,saved) (acl2::s03-reference-sampler-clocks-left sampled))
               (s03-sampler-numeric-registers-match-p ,saved sampled)))
       (coordinates `(:instance stories260k-fit03-synchronized-sampler-budgets-identify-the-same-active-phase-and-live-coordinates
                                (saved ,saved)))
       (sum `(acl2::tp-get :sum-words ,ref))
       (bits `(acl2::tp-get :draw-bits ,ref))
       (target `(acl2::tp-get :target ,ref)))
    `(progn
       (defthmd stories260k-fit03-related-draw-pins-establish-the-next-sum-or-product-operands
         (implies (and ,@base (member-equal ,phase '(:draw-sum :draw-rot)))
           (if (equal ,phase :draw-sum)
               (and (unsigned-byte-p 64 ,sum) (equal (nth 15 ,next) ,sum))
             (and (unsigned-byte-p 64 ,bits) (equal (nth 16 ,next) ,bits)
                  (equal ,target 0) (equal (nth 9 ,next) 0))))
         :hints (("Goal"
                  :use (,coordinates
                        stories260k-fit03-related-draw-pins-save-the-same-partial-sum-or-draw-and-initialize-the-product
                        s03-the-reference-draw-pins-save-the-draw-word-and-zero-the-product-at-rotation)
                  :in-theory (union-theories '(s03-sampler-numeric-registers-match-p s03-numeric-reference-sampler-phase
                                               member-equal (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t)))
       (defthmd stories260k-fit03-related-multiply-pins-establish-the-next-product-or-initial-cdf-operands
         (implies (and ,@base (equal ,phase :multiply))
           (and (unsigned-byte-p 40 ,target) (equal (nth 9 ,next) ,target)
                (unsigned-byte-p 64 ,bits) (equal (nth 16 ,next) ,bits)
                (implies (equal ,index 63)
                  (and (equal (acl2::tp-get :selected ,ref) 0) (equal (nth 2 ,next) 0)
                       (equal (acl2::tp-get :prefix ,ref) 0) (equal (nth 8 ,next) 0)))))
         :hints (("Goal"
                  :use (,coordinates
                        stories260k-fit03-related-multiply-pins-advance-the-same-draw-target-and-cdf-fields
                        s03-a-released-reference-product-pin-shifts-the-draw-and-advances-or-initializes-the-cdf
                        (:instance acl2::s03-a-released-reference-multiply-pin-preserves-the-draw-and-target-widths
                                   (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::sampled sampled))
                        (:instance acl2::s03-the-related-reference-accumulator-bounds-imply-the-exact-physical-widths
                                   (acl2::sampled sampled)))
                  :in-theory (union-theories '(s03-sampler-numeric-registers-match-p s03-numeric-reference-sampler-phase
                                               s03-sampled-numeric-timing-cut-ready-p s03-typed-sampler-registers-p
                                               s03-saved-product-input-p s03-the-product-input-row-is-saved-field-one
                                               acl2::s03-reference-sampler-timing-ready-p
                                               unsigned-byte-p integer-range-p natp member-equal (:e equal) (:e expt))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
