(in-package "SV")
(include-book "source-sampled-sampler-numeric-bank-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-numeric-read-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-numeric-mass-steps"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-numeric-draw-steps"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-numeric-cdf-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-sampler-phase-successor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defund s03-related-sampler-phase-registers-p (saved sampled)
  (b* ((phase (acl2::tp-get :phase sampled))
       (word (acl2::tp-get :row-data sampled))
       (difference (acl2::tp-get :difference sampled))
       (mass (acl2::tp-get :mass sampled))
       (sum (acl2::tp-get :sum-words sampled))
       (bits (acl2::tp-get :draw-bits sampled))
       (target (acl2::tp-get :target sampled))
       (selected (acl2::tp-get :selected sampled)))
    (and (implies (equal phase :gap)
           (and (signed-byte-p 40 word) (<= word (acl2::tp-get :maximum sampled))
                (equal (nth 5 saved) (loghead 40 word))))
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
           (and (equal (nth 8 saved) (acl2::tp-get :prefix sampled))
                (unsigned-byte-p 9 selected) (equal (nth 2 saved) selected)))
         (implies (equal phase :cross)
           (and (natp word) (<= word #x40000000) (equal (nth 5 saved) word)))))))

(local (defthmd s03-the-separate-numeric-components-suffice-for-the-sampler-relation
  (implies (and (s03-related-sampler-phase-registers-p saved sampled)
                (s03-packed-sampler-rows-match-reference-p (nth 4 saved) sampled)
                (acl2::s03-reference-sampler-bank-bounds-p sampled)
                (acl2::s03-reference-sampler-mass-accumulator-bounded-p sampled)
                (acl2::s03-reference-sampler-cdf-accumulator-bounded-p sampled)
                (signed-byte-p 40 (acl2::tp-get :maximum sampled))
                (equal (nth 3 saved) (loghead 40 (acl2::tp-get :maximum sampled)))
                (equal (nth 7 saved) (acl2::tp-get :total sampled))
                (unsigned-byte-p 64 (nth 13 saved)) (unsigned-byte-p 64 (nth 14 saved))
                (equal (acl2::tp-get :rng sampled) (list (nth 13 saved) (nth 14 saved))))
    (s03-sampler-numeric-registers-match-p saved sampled))
  :hints (("Goal"
           :in-theory (union-theories '(s03-related-sampler-phase-registers-p s03-sampler-numeric-registers-match-p)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((rom 'acl2::*s14-trained-rom*)
       (env '(s03-source-edge-environment prior pins (s260-source-configuration)))
       (clock `(s03-work-edge ,env))
       (pre `(mv-nth 1 ,clock))
       (next `(s03-service-sampler-state (mv-nth 0 ,clock)))
       (saved '(s03-service-sampler-state prior))
       (reference `(mv-nth 0 (acl2::ts-cycle pins edge ,rom sampled)))
       (phase '(acl2::tp-get :phase sampled))
       (base `((equal (car pins) 1) (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled))
               (not (acl2::s03-sampled-reference-receives-clear-p sampled))
               (s03-source-isolated-sampler-controls-p (s03-measured-paths *s03-sampler-service-paths* ,pre))
               (s03-sampled-numeric-timing-cut-ready-p ,saved)
               (acl2::s03-reference-sampler-timing-ready-p sampled)
               (equal (s03-saved-local-sampler-clock-budget ,saved) (acl2::s03-reference-sampler-clocks-left sampled))
               (< 1 (acl2::s03-reference-sampler-clocks-left sampled))
               (s03-sampler-numeric-registers-match-p ,saved sampled)))
       (before-last `(:instance acl2::s03-a-crossing-clock-with-more-than-one-clock-left-has-not-reached-the-last-row
                               (acl2::s sampled)))
       (successor `(:instance acl2::s03-an-uncancelled-nonterminal-reference-sampler-pin-follows-its-phase-successor
                             (acl2::pins pins) (acl2::edge edge) (acl2::rom ,rom) (acl2::sampled sampled)))
       (phase-theory '(s03-related-sampler-phase-registers-p acl2::s03-reference-preterminal-sampler-next-phase
                                        acl2::s03-reference-sampler-timing-ready-p unsigned-byte-p integer-range-p natp nfix
                                        member-equal (:e equal) (:e expt)))
       (cases '((s03-the-score-read-preserves-the-sampler-phase-register-relation
                  :read-score
                  (:instance stories260k-fit03-related-score-and-mass-read-pins-establish-the-next-gap-and-cdf-operands
                             (rom acl2::*s14-trained-rom*) (common (s260-source-configuration)))
                  (:instance s03-the-released-reference-sampler-pin-retains-the-maximum-and-unused-numeric-fields
                             (rom acl2::*s14-trained-rom*)))
                (s03-the-gap-or-lookup-pin-preserves-the-sampler-phase-register-relation
                  (:gap :lookup)
                  stories260k-fit03-related-gap-and-lookup-pins-establish-the-next-difference-and-mass-operands)
                (s03-the-sum-pin-preserves-the-sampler-phase-register-relation :sum)
                (s03-the-draw-pin-preserves-the-sampler-phase-register-relation
                  (:draw-sum :draw-rot)
                  (:instance stories260k-fit03-related-draw-pins-establish-the-next-sum-or-product-operands
                             (rom acl2::*s14-trained-rom*) (common (s260-source-configuration))))
                (s03-the-product-pin-preserves-the-sampler-phase-register-relation
                  :multiply
                  (:instance stories260k-fit03-related-multiply-pins-establish-the-next-product-or-initial-cdf-operands
                             (rom acl2::*s14-trained-rom*) (common (s260-source-configuration))))
                (s03-the-cdf-pin-preserves-the-sampler-phase-register-relation
                  (:read-mass :cross)
                  (:instance stories260k-fit03-related-nonterminal-cdf-pins-preserve-the-target-and-advance-the-prefix-and-selection
                             (rom acl2::*s14-trained-rom*) (common (s260-source-configuration)))
                  (:instance stories260k-fit03-related-score-and-mass-read-pins-establish-the-next-gap-and-cdf-operands
                             (rom acl2::*s14-trained-rom*) (common (s260-source-configuration))))))
       (events (loop$ for item in cases collect
                 (b* ((name (car item))
                      (phases (cadr item))
                      (uses (cddr item))
                      (guard (if (consp phases) `(member-equal ,phase ',phases)
                               `(equal ,phase ,phases))))
                   `(local (defthmd ,name
                      (implies (and ,@base ,guard)
                        (s03-related-sampler-phase-registers-p ,next ,reference))
                      :hints (("Goal"
                               :use (,successor ,before-last ,@uses)
                               :in-theory (union-theories ',phase-theory (theory 'minimal-theory))
                               :do-not '(preprocess)
                               :do-not-induct t)))))))
       (phase-cases (loop$ for item in cases collect (car item))))
    `(progn
       ,@events
       (local (defthmd s03-a-released-sampling-pin-preserves-the-phase-specific-numeric-operands
         (implies (and ,@base)
           (s03-related-sampler-phase-registers-p ,next ,reference))
         :hints (("Goal"
                  :use ,phase-cases
                  :in-theory (union-theories '(acl2::s03-reference-sampler-timing-ready-p member-equal (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-every-related-released-preterminal-pin-preserves-the-numeric-sampler-relation
         (implies (and ,@base
                       (unsigned-byte-p 64 (nth 13 ,next)) (unsigned-byte-p 64 (nth 14 ,next))
                       (equal (acl2::tp-get :rng ,reference) (list (nth 13 ,next) (nth 14 ,next))))
           (s03-sampler-numeric-registers-match-p ,next ,reference))
         :hints (("Goal"
                  :use (s03-a-released-sampling-pin-preserves-the-phase-specific-numeric-operands
                        (:instance s03-the-separate-numeric-components-suffice-for-the-sampler-relation
                                   (saved ,next) (sampled ,reference))
                        (:instance stories260k-fit03-a-related-released-sampling-pin-preserves-the-numeric-banks-maximum-and-total
                                   (rom ,rom) (common (s260-source-configuration))))
                  :in-theory (theory 'minimal-theory)
                  :do-not '(preprocess)
                  :do-not-induct t))))))
