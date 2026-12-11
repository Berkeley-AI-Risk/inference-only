(in-package "SV")
(include-book "source-sampler-reference-draw-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-live-sampler-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-sampler-transport"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-the-draw-state-update-projects-the-selected-reference-field
  (equal (acl2::tp-get field (acl2::tp-set key value sampled))
         (if (equal field key) value (acl2::tp-get field sampled)))
  :hints (("Goal"
           :induct (put-assoc-equal key value sampled)
           :in-theory (enable acl2::tp-get acl2::tp-set put-assoc-equal)))))

(make-event
  (b* ((clock '(mv-nth 0 (acl2::ts-cycle pins edge rom sampled)))
       (fields '(:sum-words :draw-bits :target :bit-index))
       (transport (loop$ for field in fields collect
                    `(:instance acl2::s03-the-released-reference-pin-sampler-data-is-the-actual-local-sampler-result
                                (acl2::pins pins) (acl2::edge edge) (acl2::rom rom)
                                (acl2::s sampled) (acl2::field ,field)))))
    `(defthmd s03-the-reference-draw-pins-save-the-draw-word-and-zero-the-product-at-rotation
       (let ((sum (equal (acl2::tp-get :phase sampled) :draw-sum))
             (word (s03-reference-draw-output-word sampled)))
         (implies (and (equal (car pins) 1) (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled))
                       (member-equal (acl2::tp-get :phase sampled) '(:draw-sum :draw-rot))
                       (not (acl2::s03-sampled-reference-receives-clear-p sampled)))
           (if sum (equal (acl2::tp-get :sum-words ,clock) word)
             (and (equal (acl2::tp-get :draw-bits ,clock) word)
                  (equal (acl2::tp-get :target ,clock) 0)
                  (equal (acl2::tp-get :bit-index ,clock) 0)))))
       :hints (("Goal"
                :use ,transport
                :in-theory (union-theories '(acl2::ts-sample-clock acl2::ts-update s03-reference-draw-output-word
                                             s03-the-draw-state-update-projects-the-selected-reference-field
                                             mv-nth member-equal car-cons cdr-cons (:e equal) (:e endp) (:e zp) (:e binary-+))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))

(local (defthmd s03-draw-product-controls-use-the-ninth-and-seventeenth-register-indices
  (and (equal (nth 9 saved) (cadr (cddddr (cddddr saved))))
       (equal (nth 17 saved) (cadr (cddddr (cddddr (cddddr (cddddr saved)))))))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s03-the-rotate-kernel-initializes-both-physical-product-controls
  (implies (and (s03-typed-sampler-registers-p saved) (equal (car saved) 6)
                (unsigned-byte-p 64 (nth 13 saved)) (unsigned-byte-p 64 (nth 15 saved)))
    (and (equal (nth 17 (s03-live-sampler-edge saved)) 0)
         (equal (nth 9 (s03-live-sampler-edge saved)) 0)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-local-sampler-clock-completes-the-draw-and-initializes-multiplication
                            (seed 0) (index 0) (score 0) (rom acl2::*s03-packed-sampling-image*)))
           :in-theory (union-theories '(s03-live-sampler-edge s03-typed-sampler-registers-p
                                        s03-select-sampler-field-expressions
                                        s03-draw-product-controls-use-the-ninth-and-seventeenth-register-indices
                                        member-equal car-cons cdr-cons
                                        (:e nth) (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((env '(s03-source-edge-environment prior pins common))
       (clock `(s03-work-edge ,env))
       (inputs `(s03-measured-paths *s03-sampler-service-paths* (mv-nth 1 ,clock)))
       (next `(s03-service-sampler-state (mv-nth 0 ,clock)))
       (reference '(mv-nth 0 (acl2::ts-cycle pins edge rom sampled))))
    `(defthmd stories260k-fit03-related-draw-pins-save-the-same-partial-sum-or-draw-and-initialize-the-product
       (b* ((saved (s03-service-sampler-state prior))
            (phase (car saved))
            (sum (equal phase 5)))
         (implies (and (equal (car pins) 1) (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled))
                       (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                       (s03-source-isolated-sampler-controls-p ,inputs)
                       (s03-sampled-numeric-timing-cut-ready-p saved) (member-equal phase '(5 6))
                       (unsigned-byte-p 64 (nth 13 saved)) (unsigned-byte-p 64 (nth 14 saved))
                       (equal (acl2::tp-get :rng sampled) (list (nth 13 saved) (nth 14 saved)))
                       (equal (acl2::tp-get :phase sampled) (if sum :draw-sum :draw-rot))
                       (implies (not sum)
                         (and (unsigned-byte-p 64 (nth 15 saved))
                              (equal (nth 15 saved) (acl2::tp-get :sum-words sampled)))))
           (if sum (and (equal (nth 15 ,next) (acl2::tp-get :sum-words ,reference))
                        (unsigned-byte-p 64 (acl2::tp-get :sum-words ,reference)))
             (and (equal (nth 16 ,next) (acl2::tp-get :draw-bits ,reference))
                  (unsigned-byte-p 64 (acl2::tp-get :draw-bits ,reference))
                  (equal (nth 9 ,next) (acl2::tp-get :target ,reference))
                  (equal (nth 17 ,next) (acl2::tp-get :bit-index ,reference))))))
       :hints (("Goal"
                :use (s03-the-reference-draw-pins-save-the-draw-word-and-zero-the-product-at-rotation
                      s03-draw-output-word-is-in-the-observed-unsigned-range
                      stories260k-fit03-an-active-physical-sampler-clock-with-inactive-writes-is-the-local-data-step
                      (:instance s03-the-rotate-kernel-initializes-both-physical-product-controls
                                 (saved (s03-service-sampler-state prior)))
                      (:instance s03-observed-draw-clocks-match-the-reference-at-the-saved-rng-and-draw-sum
                                 (seed (nth 3 ,inputs)) (index (nth 5 ,inputs)) (payload (nth 6 ,inputs))))
                :in-theory (union-theories '(s03-source-isolated-sampler-controls-p
                                             s03-sampled-numeric-timing-cut-ready-p member-equal (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
