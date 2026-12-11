(in-package "SV")
(include-book "source-sampled-preterminal-service-record"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-coordinate-alignment"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-cdf-saved-operands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-sampler-accumulator-bounds"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-sampler-numeric-registers-match-p (saved sampled)
  (b* ((phase (acl2::tp-get :phase sampled))
       (maximum (acl2::tp-get :maximum sampled))
       (total (acl2::tp-get :total sampled))
       (word (acl2::tp-get :row-data sampled))
       (target (acl2::tp-get :target sampled))
       (prefix (acl2::tp-get :prefix sampled))
       (selected (acl2::tp-get :selected sampled))
       (bits (acl2::tp-get :draw-bits sampled))
       (difference (acl2::tp-get :difference sampled))
       (mass (acl2::tp-get :mass sampled))
       (sum (acl2::tp-get :sum-words sampled)))
    (and (s03-packed-sampler-rows-match-reference-p (nth 4 saved) sampled)
         (acl2::s03-reference-sampler-bank-bounds-p sampled)
         (acl2::s03-reference-sampler-mass-accumulator-bounded-p sampled)
         (acl2::s03-reference-sampler-cdf-accumulator-bounded-p sampled)
         (signed-byte-p 40 maximum) (equal (nth 3 saved) (loghead 40 maximum))
         (equal (nth 7 saved) total)
         (unsigned-byte-p 64 (nth 13 saved)) (unsigned-byte-p 64 (nth 14 saved))
         (equal (acl2::tp-get :rng sampled) (list (nth 13 saved) (nth 14 saved)))
         (implies (equal phase :gap)
           (and (signed-byte-p 40 word) (<= word maximum) (equal (nth 5 saved) (loghead 40 word))))
         (implies (equal phase :lookup)
           (and (unsigned-byte-p 40 difference) (equal (nth 6 saved) difference)))
         (implies (equal phase :sum)
           (and (natp mass) (<= mass #x40000000) (equal (nth 10 saved) mass)))
         (implies (equal phase :draw-rot)
           (and (unsigned-byte-p 64 sum) (equal (nth 15 saved) sum)))
         (implies (equal phase :multiply)
           (and (unsigned-byte-p 64 bits) (equal (nth 16 saved) bits)))
         (implies (member-equal phase '(:multiply :read-mass :cross))
           (and (unsigned-byte-p 40 target) (equal (nth 9 saved) target)))
         (implies (member-equal phase '(:read-mass :cross))
           (and (equal (nth 8 saved) prefix)
                (unsigned-byte-p 9 selected) (equal (nth 2 saved) selected)))
         (implies (equal phase :cross)
           (and (natp word) (<= word #x40000000) (equal (nth 5 saved) word))))))

(local (defthmd s03-the-sampler-row-register-is-the-second-slot
  (equal (nth 1 saved) (cadr saved))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s03-a-synchronized-numeric-sampler-has-related-cdf-registers-in-phase-nine
  (implies (and (s03-sampled-numeric-timing-cut-ready-p saved)
                (acl2::s03-reference-sampler-timing-ready-p sampled)
                (equal (s03-saved-local-sampler-clock-budget saved)
                       (acl2::s03-reference-sampler-clocks-left sampled))
                (s03-sampler-numeric-registers-match-p saved sampled)
                (equal (car saved) 9))
    (s03-saved-cdf-operands-match-p saved sampled))
  :hints (("Goal"
           :use (stories260k-fit03-synchronized-sampler-budgets-identify-the-same-active-phase-and-live-coordinates
                 (:instance acl2::s03-the-related-reference-accumulator-bounds-imply-the-exact-physical-widths
                            (acl2::sampled sampled)))
           :in-theory (union-theories '(s03-sampler-numeric-registers-match-p s03-saved-cdf-operands-match-p
                                        s03-numeric-reference-sampler-phase acl2::s03-reference-sampler-timing-ready-p
                                        s03-the-sampler-row-register-is-the-second-slot
                                        unsigned-byte-p integer-range-p natp
                                        member-equal (:e equal) (:e expt))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(make-event
  (b* ((env '(s03-source-edge-environment prior pins common))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (saved '(s03-service-sampler-state prior)))
    `(defthmd stories260k-fit03-synchronized-sampler-registers-determine-the-observed-operands-on-each-preterminal-pin
       (implies (and (s03-sampled-numeric-timing-cut-ready-p ,saved)
                     (acl2::s03-reference-sampler-timing-ready-p sampled)
                     (equal (s03-saved-local-sampler-clock-budget ,saved)
                            (acl2::s03-reference-sampler-clocks-left sampled))
                     (< 1 (acl2::s03-reference-sampler-clocks-left sampled))
                     (s03-sampler-numeric-registers-match-p ,saved sampled))
         (s03-source-preterminal-sampler-operands-match-p ,saved ,pre sampled))
       :hints (("Goal"
                :use ((:instance stories260k-fit03-synchronized-sampler-budgets-identify-the-same-active-phase-and-live-coordinates
                                 (saved ,saved))
                      (:instance acl2::s03-the-related-reference-accumulator-bounds-imply-the-exact-physical-widths
                                 (acl2::sampled sampled))
                      (:instance acl2::s03-a-crossing-clock-with-more-than-one-clock-left-has-not-reached-the-last-row
                                 (acl2::s sampled))
                      (:instance acl2::s03-reference-sampler-bank-bounds-p-necc
                                 (acl2::sampled sampled) (acl2::probe (acl2::tp-get :row sampled)))
                      (:instance s03-packed-sampler-rows-match-reference-p-necc
                                 (probe (acl2::tp-get :row sampled)) (packed (nth 4 ,saved)))
                      (:instance s03-a-synchronized-numeric-sampler-has-related-cdf-registers-in-phase-nine
                                 (saved ,saved))
                      stories260k-fit03-related-saved-cdf-registers-give-the-exact-live-observer-operands)
                :in-theory (union-theories '(s03-sampler-numeric-registers-match-p s03-source-preterminal-sampler-operands-match-p
                                             s03-numeric-reference-sampler-phase acl2::s03-reference-sampler-timing-ready-p
                                             acl2::s03-reference-sampler-logit-address-p
                                             s03-sampled-numeric-timing-cut-ready-p s03-typed-sampler-registers-p
                                             s03-the-sampler-row-register-is-the-second-slot s03-saved-product-input-p
                                             unsigned-byte-p integer-range-p natp nfix
                                             member-equal (:e equal) (:e expt))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
