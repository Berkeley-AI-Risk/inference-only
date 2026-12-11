(in-package "SV")
(include-book "source-sampled-sampler-numeric-relation"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-gap-word"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-mass-word"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-saved-mass-loop-row-is-field-one
  (equal (nth 1 saved) (cadr saved))
  :hints (("Goal" :in-theory (enable nth)))))

(make-event
  (b* ((rom 'acl2::*s14-trained-rom*)
       (env '(s03-source-edge-environment prior pins (s260-source-configuration)))
       (clock `(s03-work-edge ,env))
       (pre `(mv-nth 1 ,clock))
       (next `(s03-service-sampler-state (mv-nth 0 ,clock)))
       (saved '(s03-service-sampler-state prior))
       (ref `(mv-nth 0 (acl2::ts-cycle pins edge ,rom sampled))))
    `(defthmd stories260k-fit03-related-gap-and-lookup-pins-establish-the-next-difference-and-mass-operands
       (let ((phase (acl2::tp-get :phase sampled))
             (difference (acl2::tp-get :difference ,ref))
             (mass (acl2::tp-get :mass ,ref)))
         (implies (and (equal (car pins) 1) (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled))
                       (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                       (s03-source-isolated-sampler-controls-p (s03-measured-paths *s03-sampler-service-paths* ,pre))
                       (s03-sampled-numeric-timing-cut-ready-p ,saved)
                       (acl2::s03-reference-sampler-timing-ready-p sampled)
                       (equal (s03-saved-local-sampler-clock-budget ,saved)
                              (acl2::s03-reference-sampler-clocks-left sampled))
                       (s03-sampler-numeric-registers-match-p ,saved sampled)
                       (member-equal phase '(:gap :lookup)))
           (if (equal phase :gap)
               (and (unsigned-byte-p 40 difference) (equal (nth 6 ,next) difference))
             (and (natp mass) (<= mass #x40000000) (equal (nth 10 ,next) mass)))))
       :hints (("Goal"
                :use ((:instance stories260k-fit03-a-related-gap-pin-saves-the-exact-nonnegative-forty-bit-difference-in-both-models
                                 (rom ,rom))
                      stories260k-fit03-a-released-related-mass-lookup-saves-the-same-bounded-q30-word-in-both-models
                      (:instance stories260k-fit03-synchronized-sampler-budgets-identify-the-same-active-phase-and-live-coordinates
                                 (saved ,saved)))
                :in-theory (union-theories '(s03-sampler-numeric-registers-match-p s03-numeric-reference-sampler-phase
                                             acl2::s03-reference-sampler-timing-ready-p
                                             s03-the-saved-mass-loop-row-is-field-one
                                             member-equal (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
