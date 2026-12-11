(in-package "SV")
(include-book "source-sampler-timing-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-timing"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-numeric-reference-sampler-phase (phase)
  (case phase
    (:read-score 1) (:gap 2) (:lookup 3) (:sum 4)
    (:draw-sum 5) (:draw-rot 6) (:multiply 7) (:read-mass 8) (:cross 9)
    (otherwise 0)))

(local (defthmd s03-the-reference-sampler-budget-is-the-numeric-budget-at-the-reference-coordinate
  (let* ((phase (s03-numeric-reference-sampler-phase (acl2::tp-get :phase sampled)))
         (row (acl2::tp-get :row sampled))
         (index (acl2::tp-get :bit-index sampled)))
    (implies (acl2::s03-reference-sampler-timing-ready-p sampled)
      (and (member-equal phase '(1 2 3 4 5 6 7 8 9))
           (unsigned-byte-p 9 row) (implies (equal phase 7) (unsigned-byte-p 6 index))
           (equal (acl2::s03-reference-sampler-clocks-left sampled)
                  (s03-sampler-clocks-left phase row index)))))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::s03-reference-sampler-timing-ready-p
                                        acl2::s03-reference-sampler-clocks-left
                                        s03-numeric-reference-sampler-phase s03-sampler-clocks-left
                                        member-equal (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthm s03-distinct-slots-in-four-clock-rows-have-distinct-countdowns
  (implies (and (integerp x) (integerp y)
                (integerp a) (<= 1 a) (<= a 4)
                (integerp b) (<= 1 b) (<= b 4)
                (equal (+ (* 4 x) a) (+ (* 4 y) b)))
    (and (equal x y) (equal a b)))
  :hints (("Goal" :cases ((< x y) (< y x)) :do-not-induct t))
  :rule-classes nil))

(local (defthm s03-distinct-slots-in-two-clock-rows-have-distinct-countdowns
  (implies (and (integerp x) (integerp y)
                (integerp a) (<= 1 a) (<= a 2)
                (integerp b) (<= 1 b) (<= b 2)
                (equal (+ (* 2 x) a) (+ (* 2 y) b)))
    (and (equal x y) (equal a b)))
  :hints (("Goal" :cases ((< x y) (< y x)) :do-not-induct t))
  :rule-classes nil))

(local (defthm s03-a-numeric-sampler-countdown-fixes-the-phase-and-each-live-coordinate
  (implies (and (member-equal phase '(1 2 3 4 5 6 7 8 9))
                (member-equal other-phase '(1 2 3 4 5 6 7 8 9))
                (unsigned-byte-p 9 row) (unsigned-byte-p 9 other-row)
                (implies (equal phase 7) (unsigned-byte-p 6 index))
                (implies (equal other-phase 7) (unsigned-byte-p 6 other-index))
                (equal (s03-sampler-clocks-left phase row index)
                       (s03-sampler-clocks-left other-phase other-row other-index)))
    (and (equal phase other-phase)
         (implies (member-equal phase '(1 2 3 4 8 9)) (equal row other-row))
         (implies (equal phase 7) (equal index other-index))))
  :hints (("Goal"
           :use ((:instance s03-distinct-slots-in-four-clock-rows-have-distinct-countdowns
                            (x (- row)) (y (- other-row)) (a (- 5 phase)) (b (- 5 other-phase)))
                 (:instance s03-distinct-slots-in-two-clock-rows-have-distinct-countdowns
                            (x (- row)) (y (- other-row)) (a (- 10 phase)) (b (- 10 other-phase))))
           :in-theory (enable s03-sampler-clocks-left unsigned-byte-p integer-range-p)
           :do-not-induct t))
  :rule-classes nil))

(defthmd stories260k-fit03-synchronized-sampler-budgets-identify-the-same-active-phase-and-live-coordinates
  (let ((phase (car saved)))
    (implies (and (s03-sampled-numeric-timing-cut-ready-p saved)
                  (acl2::s03-reference-sampler-timing-ready-p sampled)
                  (equal (s03-saved-local-sampler-clock-budget saved)
                         (acl2::s03-reference-sampler-clocks-left sampled)))
      (and (equal phase (s03-numeric-reference-sampler-phase (acl2::tp-get :phase sampled)))
           (implies (member-equal phase '(1 2 3 4 8 9))
             (equal (cadr saved) (acl2::tp-get :row sampled)))
           (implies (equal phase 7)
             (equal (nth 17 saved) (acl2::tp-get :bit-index sampled))))))
  :hints (("Goal"
           :use (s03-the-reference-sampler-budget-is-the-numeric-budget-at-the-reference-coordinate
                 (:instance s03-a-numeric-sampler-countdown-fixes-the-phase-and-each-live-coordinate
                            (phase (car saved)) (row (cadr saved)) (index (nth 17 saved))
                            (other-phase (s03-numeric-reference-sampler-phase (acl2::tp-get :phase sampled)))
                            (other-row (acl2::tp-get :row sampled)) (other-index (acl2::tp-get :bit-index sampled))))
           :in-theory (union-theories '(s03-sampled-numeric-timing-cut-ready-p s03-live-sampler-phase-p
                                        s03-saved-local-sampler-clock-budget)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
