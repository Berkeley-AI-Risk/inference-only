(in-package "SV")
(include-book "source-sampled-sampler-numeric-relation"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-bounded-row-data"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-packed-bank-is-the-fifth-saved-register
  (equal (nth 4 saved) (car (cddddr saved)))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s03-the-packed-typed-sampler-bank-fits-its-physical-read-port
  (implies (s03-typed-sampler-registers-p saved)
    (s03-sampler-packed-rows-fit-p (nth 4 saved)))
  :hints (("Goal"
           :in-theory (e/d (s03-typed-sampler-registers-p s03-four-state-words-fit-the-declared-widths-p
                            s03-sampler-packed-rows-fit-p s03-the-packed-bank-is-the-fifth-saved-register)
                           (nth unsigned-byte-p integer-range-p 4vec->upper 4vec->lower 4vec-p))
           :do-not-induct t))))

(local (defthmd s03-the-saved-row-address-is-the-second-numeric-sampler-register
  (equal (nth 1 saved) (cadr saved))
  :hints (("Goal" :in-theory (enable nth)))))

(make-event
  (b* ((env '(s03-source-edge-environment prior pins common))
       (clock `(s03-work-edge ,env))
       (pre `(mv-nth 1 ,clock))
       (next `(s03-service-sampler-state (mv-nth 0 ,clock)))
       (saved '(s03-service-sampler-state prior))
       (ref '(mv-nth 0 (acl2::ts-cycle pins edge rom sampled))))
    `(defthmd stories260k-fit03-related-score-and-mass-read-pins-establish-the-next-gap-and-cdf-operands
       (let ((phase (acl2::tp-get :phase sampled))
             (word (acl2::tp-get :row-data ,ref)))
         (implies (and (equal (car pins) 1) (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled))
                       (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                       (s03-source-isolated-sampler-controls-p (s03-measured-paths *s03-sampler-service-paths* ,pre))
                       (s03-sampled-numeric-timing-cut-ready-p ,saved)
                       (acl2::s03-reference-sampler-timing-ready-p sampled)
                       (equal (s03-saved-local-sampler-clock-budget ,saved)
                              (acl2::s03-reference-sampler-clocks-left sampled))
                       (s03-sampler-numeric-registers-match-p ,saved sampled)
                       (member-equal phase '(:read-score :read-mass)))
           (if (equal phase :read-score)
               (and (signed-byte-p 40 word) (<= word (acl2::tp-get :maximum sampled))
                    (equal (nth 5 ,next) (loghead 40 word)))
             (and (natp word) (<= word #x40000000) (equal (nth 5 ,next) word)))))
       :hints (("Goal"
                :use (stories260k-fit03-a-related-score-or-mass-read-pin-latches-the-same-word-in-both-models
                      s03-the-bounded-reference-bank-gives-the-required-value-bounds-on-either-read-pin
                      (:instance s03-the-packed-typed-sampler-bank-fits-its-physical-read-port (saved ,saved))
                      (:instance stories260k-fit03-synchronized-sampler-budgets-identify-the-same-active-phase-and-live-coordinates
                                 (saved ,saved)))
                :in-theory (union-theories '(s03-sampler-numeric-registers-match-p s03-numeric-reference-sampler-phase
                                             s03-sampled-numeric-timing-cut-ready-p acl2::s03-reference-sampler-timing-ready-p
                                             s03-the-saved-row-address-is-the-second-numeric-sampler-register
                                             member-equal (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
