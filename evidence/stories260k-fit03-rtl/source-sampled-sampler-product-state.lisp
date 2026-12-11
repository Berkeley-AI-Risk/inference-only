(in-package "SV")
(include-book "source-sampler-reference-product-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-live-sampler-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-sampler-transport"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-each-reference-product-field-update-keeps-the-other-fields
  (equal (acl2::tp-get field (acl2::tp-set key value sampled))
         (if (equal field key) value (acl2::tp-get field sampled)))
  :hints (("Goal"
           :induct (put-assoc-equal key value sampled)
           :in-theory (enable acl2::tp-get acl2::tp-set put-assoc-equal)))))

(make-event
  (b* ((next '(mv-nth 0 (acl2::ts-cycle pins edge rom sampled)))
       (fields '(:target :draw-bits :bit-index :prefix :selected))
       (transport (loop$ for field in fields collect
                    `(:instance acl2::s03-the-released-reference-pin-sampler-data-is-the-actual-local-sampler-result
                                (acl2::pins pins) (acl2::edge edge) (acl2::rom rom)
                                (acl2::s sampled) (acl2::field ,field)))))
    `(defthmd s03-a-released-reference-product-pin-shifts-the-draw-and-advances-or-initializes-the-cdf
       (b* ((index (acl2::tp-get :bit-index sampled))
            (bits (acl2::tp-get :draw-bits sampled))
            (total (acl2::tp-get :total sampled))
            (target (acl2::tp-get :target sampled)))
         (implies (and (equal (car pins) 1) (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled))
                       (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                       (equal (acl2::tp-get :phase sampled) :multiply)
                       (natp index) (natp bits) (natp target) (natp total))
           (and (equal (acl2::tp-get :target ,next) (acl2::ts-product-step target total (mod bits 2)))
                (equal (acl2::tp-get :draw-bits ,next) (ash bits -1))
                (equal (acl2::tp-get :bit-index ,next) (1+ index))
                (implies (equal index 63)
                  (and (equal (acl2::tp-get :prefix ,next) 0) (equal (acl2::tp-get :selected ,next) 0))))))
       :hints (("Goal"
                :use ,transport
                :in-theory (union-theories '(acl2::ts-sample-clock acl2::ts-update
                                             s03-each-reference-product-field-update-keeps-the-other-fields
                                             mv-nth member-equal nfix natp car-cons cdr-cons
                                             (:e equal) (:e endp) (:e zp) (:e binary-+))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))

(local (defthmd s03-the-nonfinal-product-index-increment-fits-in-its-field
  (implies (and (unsigned-byte-p 6 index) (not (equal index 63)))
    (equal (loghead 6 (1+ index)) (1+ index)))
  :hints (("Goal"
           :in-theory (e/d (acl2::loghead-identity unsigned-byte-p integer-range-p) (loghead))
           :do-not-induct t))))

(make-event
  (b* ((env '(s03-source-edge-environment prior pins common))
       (clock `(s03-work-edge ,env))
       (inputs `(s03-measured-paths *s03-sampler-service-paths* (mv-nth 1 ,clock)))
       (next `(s03-service-sampler-state (mv-nth 0 ,clock)))
       (saved '(s03-service-sampler-state prior))
       (reference '(mv-nth 0 (acl2::ts-cycle pins edge rom sampled))))
    `(defthmd stories260k-fit03-related-multiply-pins-advance-the-same-draw-target-and-cdf-fields
       (b* ((index (acl2::tp-get :bit-index sampled)))
         (implies (and (equal (car pins) 1) (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled))
                       (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                       (equal (acl2::tp-get :phase sampled) :multiply)
                       (s03-saved-product-input-p ,saved)
                       (s03-sampled-numeric-timing-cut-ready-p ,saved)
                       (s03-source-isolated-sampler-controls-p ,inputs)
                       (equal (nth 17 ,saved) index)
                       (equal (nth 16 ,saved) (acl2::tp-get :draw-bits sampled))
                       (equal (nth 7 ,saved) (acl2::tp-get :total sampled))
                       (equal (nth 9 ,saved) (acl2::tp-get :target sampled)))
           (and (equal (nth 9 ,next) (acl2::tp-get :target ,reference))
                (equal (nth 16 ,next) (acl2::tp-get :draw-bits ,reference))
                (if (equal index 63)
                    (and (equal (nth 2 ,next) (acl2::tp-get :selected ,reference))
                         (equal (nth 8 ,next) (acl2::tp-get :prefix ,reference)))
                  (equal (nth 17 ,next) (acl2::tp-get :bit-index ,reference))))))
       :hints (("Goal"
                :use (s03-a-released-reference-product-pin-shifts-the-draw-and-advances-or-initializes-the-cdf
                      (:instance s03-the-nonfinal-product-index-increment-fits-in-its-field
                                 (index (acl2::tp-get :bit-index sampled)))
                      stories260k-fit03-an-active-physical-sampler-clock-with-inactive-writes-is-the-local-data-step
                      (:instance s03-product-physical-update-reads-the-selected-next-words (saved ,saved))
                      (:instance s03-observed-multiply-clock-matches-the-reference-bit-and-accumulator
                                 (seed (nth 3 ,inputs)) (index (nth 5 ,inputs)) (payload (nth 6 ,inputs))))
                :in-theory (union-theories '(s03-source-isolated-sampler-controls-p s03-saved-product-input-p
                                             s03-product-registers s03-live-sampler-edge s03-configured-local-product-clock
                                             unsigned-byte-p integer-range-p natp car-cons cdr-cons cons-equal
                                             (:e equal) (:e expt))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
