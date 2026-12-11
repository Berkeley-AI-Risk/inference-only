(in-package "SV")
(include-book "source-sampler-reference-read-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-reference-gap-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-reference-lookup-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-reference-sum-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-reference-draw-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-reference-product-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-reference-nonterminal-cdf"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-active-run"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-source-preterminal-sampler-operands-match-p (saved pre sampled)
  (b* ((phase (car saved))
       (row (acl2::tp-get :row sampled))
       (ref-phase (acl2::tp-get :phase sampled)))
    (case phase
      ((1 8)
       (let ((word (acl2::ts-row row sampled)))
         (and (equal ref-phase (if (equal phase 1) :read-score :read-mass))
              (unsigned-byte-p 9 row) (equal (cadr saved) row)
              (if (equal phase 1) (signed-byte-p 40 word) (unsigned-byte-p 40 word))
              (equal (s03-read-physical-sampler-row row (nth 4 saved)) (loghead 40 word)))))
      (2
       (let ((maximum (acl2::tp-get :maximum sampled)) (score (acl2::tp-get :row-data sampled)))
         (and (equal ref-phase :gap)
              (unsigned-byte-p 9 row) (equal (cadr saved) row)
              (signed-byte-p 40 maximum) (signed-byte-p 40 score) (<= score maximum)
              (equal (nth 3 saved) (loghead 40 maximum))
              (equal (nth 5 saved) (loghead 40 score)))))
      (3
       (let ((difference (acl2::tp-get :difference sampled)))
         (and (equal ref-phase :lookup)
              (unsigned-byte-p 9 row) (equal (cadr saved) row)
              (unsigned-byte-p 40 difference) (equal (nth 6 saved) difference))))
      (4
       (let ((mass (acl2::tp-get :mass sampled)) (total (acl2::tp-get :total sampled)))
         (and (equal ref-phase :sum)
              (unsigned-byte-p 9 row) (equal (cadr saved) row)
              (unsigned-byte-p 31 mass) (equal (nth 10 saved) mass)
              (unsigned-byte-p 39 total) (equal (nth 7 saved) total))))
      ((5 6)
       (and (equal ref-phase (if (equal phase 5) :draw-sum :draw-rot))
            (unsigned-byte-p 64 (nth 13 saved)) (unsigned-byte-p 64 (nth 14 saved))
            (equal (acl2::tp-get :rng sampled) (list (nth 13 saved) (nth 14 saved)))
            (implies (equal phase 6)
              (and (unsigned-byte-p 64 (nth 15 saved))
                   (equal (nth 15 saved) (acl2::tp-get :sum-words sampled))))))
      (7
       (and (equal ref-phase :multiply) (s03-saved-product-input-p saved)
            (equal (nth 17 saved) (acl2::tp-get :bit-index sampled))
            (equal (nth 16 saved) (acl2::tp-get :draw-bits sampled))
            (equal (nth 7 saved) (acl2::tp-get :total sampled))
            (equal (nth 9 saved) (acl2::tp-get :target sampled))))
      (9
       (and (not (equal row 511))
            (equal (s260-pin '("sampler" . "phase") pre) 9)
            (s03-cdf-physical-fields-match-reference-p pre sampled)))
      (otherwise nil))))

(local (defthmd s03-the-sampler-row-and-bank-are-saved-words-one-and-four
  (and (equal (nth 1 saved) (cadr saved))
       (equal (nth 4 saved) (car (cddddr saved))))
  :hints (("Goal" :in-theory (enable nth) :do-not-induct t))))

(local (defmacro s03-prove-related-sampler-phase-events (name phases theorem)
  (b* ((common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pins ,common))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (post `(mv-nth 2 (s03-work-edge ,env)))
       (saved '(s03-service-sampler-state prior))
       (contacts `(s03-measured-paths *s03-sampler-service-paths* ,pre))
       (seed `(nth 3 ,contacts))
       (index `(nth 5 ,contacts))
       (payload `(nth 6 ,contacts))
       (rom 'acl2::*s14-trained-rom*)
       (arguments
        (case theorem
          (stories260k-fit03-the-released-physical-sampler-read-effect-is-the-reference-read-at-the-same-row
           `((reference sampled) (rom ,rom) (seed ,seed) (index ,index) (score ,payload)))
          (s03-observed-sampler-gap-matches-its-reference-record-when-the-saved-operands-agree
           `((reference sampled) (rom ,rom) (seed ,seed) (index ,index) (payload ,payload)))
          (s03-observed-sampler-mass-lookup-matches-the-reference-at-the-saved-difference
           `((reference sampled) (seed ,seed) (index ,index) (payload ,payload)))
          (s03-the-live-nonterminal-cdf-clock-matches-the-reference-crossing-without-commit
           `((env ,env) (rom ,rom)))
          (otherwise
           `((common ,common) (rom ,rom) (seed ,seed) (index ,index) (payload ,payload))))))
    `(defthmd ,name
       (implies (and (member-equal (car ,saved) ',phases)
                     (s03-source-preterminal-sampler-operands-match-p ,saved ,pre sampled)
                     (s03-source-isolated-sampler-controls-p ,contacts))
         (equal (s03-observed-sampler-phase-effects ,pre ,post (acl2::tp-get :owner sampled))
                (mv-nth 1 (acl2::ts-sample-clock ,rom sampled))))
       :hints (("Goal"
                :use ((:instance ,theorem ,@arguments)
                      ,@(if (equal phases '(9))
                            `((:instance s03-released-sampler-input-vector-gives-the-observed-control-pins
                                         (pre ,pre) (seed ,seed) (index ,index) (score ,payload)))
                          nil))
                :in-theory (union-theories '(s03-source-preterminal-sampler-operands-match-p
                                             s03-the-sampler-row-and-bank-are-saved-words-one-and-four
                                             s03-source-isolated-sampler-controls-p member-equal (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t))))))

(local (s03-prove-related-sampler-phase-events s03-related-score-and-mass-reads-match-the-reference (1 8)
  stories260k-fit03-the-released-physical-sampler-read-effect-is-the-reference-read-at-the-same-row))
(local (s03-prove-related-sampler-phase-events s03-the-related-gap-clock-matches-the-reference (2)
  s03-observed-sampler-gap-matches-its-reference-record-when-the-saved-operands-agree))
(local (s03-prove-related-sampler-phase-events s03-the-related-mass-lookup-clock-matches-the-reference (3)
  s03-observed-sampler-mass-lookup-matches-the-reference-at-the-saved-difference))
(local (s03-prove-related-sampler-phase-events s03-the-related-mass-store-and-add-clock-matches-the-reference (4)
  s03-observed-sampler-mass-store-and-add-match-the-reference-clock-in-order))
(local (s03-prove-related-sampler-phase-events s03-the-related-draw-clocks-match-the-reference (5 6)
  s03-observed-draw-clocks-match-the-reference-at-the-saved-rng-and-draw-sum))
(local (s03-prove-related-sampler-phase-events s03-the-related-multiply-clock-matches-the-reference (7)
  s03-observed-multiply-clock-matches-the-reference-bit-and-accumulator))
(local (s03-prove-related-sampler-phase-events s03-the-related-preterminal-crossing-matches-the-reference (9)
  s03-the-live-nonterminal-cdf-clock-matches-the-reference-crossing-without-commit))

(local (defthmd s03-related-preterminal-operands-have-an-active-sampler-phase
  (implies (s03-source-preterminal-sampler-operands-match-p saved pre sampled)
    (member-equal (car saved) '(1 2 3 4 5 6 7 8 9)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-source-preterminal-sampler-operands-match-p member-equal (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd stories260k-fit03-the-preterminal-sampler-observations-match-every-reference-sampler-phase-with-related-operands
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       (saved (s03-service-sampler-state prior))
       (contacts (s03-measured-paths *s03-sampler-service-paths* pre)))
    (implies (and (s03-source-preterminal-sampler-operands-match-p saved pre sampled)
                  (s03-source-isolated-sampler-controls-p contacts))
      (equal (s03-observed-sampler-phase-effects pre post (acl2::tp-get :owner sampled))
             (mv-nth 1 (acl2::ts-sample-clock acl2::*s14-trained-rom* sampled)))))
  :hints (("Goal"
           :use ((:instance s03-related-preterminal-operands-have-an-active-sampler-phase
                            (saved (s03-service-sampler-state prior))
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration))))))
                 s03-related-score-and-mass-reads-match-the-reference
                 s03-the-related-gap-clock-matches-the-reference
                 s03-the-related-mass-lookup-clock-matches-the-reference
                 s03-the-related-mass-store-and-add-clock-matches-the-reference
                 s03-the-related-draw-clocks-match-the-reference
                 s03-the-related-multiply-clock-matches-the-reference
                 s03-the-related-preterminal-crossing-matches-the-reference)
           :in-theory (union-theories '(member-equal (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
