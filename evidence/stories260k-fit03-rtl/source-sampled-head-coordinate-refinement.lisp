(in-package "SV")
(include-book "source-head-clock-offsets"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-head-clock-budget"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-head-logit-row-coordinate"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))

(defund s03-synchronized-head-clocks-p (cursor rom pos reference)
  (and (acl2::s03-reference-head-clock-state-p rom pos reference)
       (equal (s03-head-clocks-left cursor) (acl2::s03-reference-head-clocks-left pos reference))
       (if (consp (acl2::tp-get :plan reference))
           (s03-head-live-cursor-p cursor)
         (equal cursor '(0 99 0 0 0 0)))))

(local (defthmd s03-the-reference-mac-index-decomposes-into-its-row-and-column
  (implies (unsigned-byte-p 15 index)
    (and (unsigned-byte-p 6 (mod index 64))
         (equal (* 8 index) (+ (* 512 (floor index 64)) (* 8 (mod index 64))))))
  :hints (("Goal"
           :use ((:instance acl2::mod-bounded-by-modulus (acl2::x index) (acl2::y 64)))
           :in-theory (e/d (mod unsigned-byte-p integer-range-p)
                           (floor acl2::mod-bounded-by-modulus))
           :do-not-induct t))))

(local (defthmd s03-the-reference-head-budget-exposes-the-exact-stage-age-and-coordinate
  (let ((index (acl2::tp-get :index reference)) (age (acl2::tp-get :age reference))
        (left (acl2::s03-reference-head-clocks-left pos reference)))
    (and (implies (acl2::s03-reference-logit-clear-pin-state-p rom pos reference)
           (and (unsigned-byte-p 9 index) (unsigned-byte-p 3 age)
                (equal left (- 266240 (+ (* 8 index) age)))))
         (implies (acl2::s03-reference-logit-pin-state-p rom pos reference)
           (and (unsigned-byte-p 9 (floor index 64)) (unsigned-byte-p 6 (mod index 64))
                (unsigned-byte-p 3 age)
                (equal left (- 262144 (+ (* 512 (floor index 64)) (* 8 (mod index 64)) age)))))))
  :hints (("Goal"
           :use ((:instance acl2::s03-a-valid-head-instruction-index-identifies-a-nine-bit-logit-row
                            (acl2::index (acl2::tp-get :index reference)))
                 (:instance s03-the-reference-mac-index-decomposes-into-its-row-and-column
                            (index (acl2::tp-get :index reference))))
           :in-theory (e/d (acl2::s03-reference-logit-clear-pin-state-p acl2::s03-reference-logit-pin-state-p
                            acl2::s03-reference-head-clocks-left acl2::s03-reference-logit-clear-clocks-left
                            acl2::s03-reference-logit-clocks-left unsigned-byte-p integer-range-p nfix natp)
                           (acl2::tp-get floor mod acl2::s03-sampled-latched-transaction-matches-p))
           :do-not-induct t))))

(defthm stories260k-fit03-synchronized-head-budgets-identify-the-exact-physical-clear-and-mac-coordinates
  (let ((index (acl2::tp-get :index reference)) (age (acl2::tp-get :age reference)))
    (implies (s03-synchronized-head-clocks-p cursor rom pos reference)
      (and (implies (acl2::s03-reference-logit-clear-pin-state-p rom pos reference)
             (equal cursor (list 1 98 age index 0 0)))
           (implies (acl2::s03-reference-logit-pin-state-p rom pos reference)
             (equal cursor (list 1 99 age (floor index 64) (mod index 64) 0))))))
  :hints (("Goal"
           :use (s03-the-reference-head-budget-exposes-the-exact-stage-age-and-coordinate
                 (:instance stories260k-fit03-the-head-clock-budget-identifies-the-physical-clear-and-mac-coordinates
                            (row (acl2::tp-get :index reference)) (age (acl2::tp-get :age reference)) (lane 0))
                 (:instance stories260k-fit03-the-head-clock-budget-identifies-the-physical-clear-and-mac-coordinates
                            (row (floor (acl2::tp-get :index reference) 64))
                            (lane (mod (acl2::tp-get :index reference) 64)) (age (acl2::tp-get :age reference))))
           :in-theory (union-theories '(s03-synchronized-head-clocks-p
                                        acl2::s03-reference-logit-clear-pin-state-p acl2::s03-reference-logit-pin-state-p
                                        (:e consp) (:e unsigned-byte-p) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)

(local (defthmd s03-a-valid-reference-head-has-a-plan-exactly-while-its-budget-is-positive
  (implies (acl2::s03-reference-head-clock-state-p rom pos reference)
    (iff (consp (acl2::tp-get :plan reference))
         (< 0 (acl2::s03-reference-head-clocks-left pos reference))))
  :hints (("Goal"
           :in-theory (e/d (acl2::s03-reference-head-clock-state-p acl2::s03-reference-logit-clear-pin-state-p
                            acl2::s03-reference-logit-pin-state-p acl2::s03-reference-head-clocks-left
                            acl2::s03-reference-logit-clear-clocks-left acl2::s03-reference-logit-clocks-left
                            unsigned-byte-p integer-range-p nfix natp)
                           (acl2::tp-get acl2::s03-sampled-latched-transaction-matches-p))
           :do-not-induct t))))

(defthmd stories260k-fit03-a-released-related-source-and-reference-head-clock-advances-both-coordinates-together
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (cursor (s03-head-saved-cursor prior))
       ((mv after & &) (acl2::ts-cycle pins edge rom reference)))
    (implies (and (s03-synchronized-head-clocks-p cursor rom pos reference)
                  (consp (acl2::tp-get :plan reference)) (equal (car pins) 1)
                  (equal (s03-core-saved-fault prior) 0)
                  (s03-head-reset-released-and-not-cancelled-p pre)
                  (not (acl2::s03-sampled-reference-receives-clear-p reference)))
      (and (s03-synchronized-head-clocks-p (s03-head-saved-cursor next) rom pos after)
           (equal (s03-core-saved-fault next) 0))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-extracted-head-clock-decreases-the-budget-and-advances-score-order
                            (cursor (s03-head-saved-cursor prior)))
                 s03-released-source-head-edge-refines-the-extracted-score-order-clock
                 (:instance acl2::s03-one-released-reference-head-clock-preserves-its-schedule-and-decrements-the-combined-budget
                            (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::pos pos) (acl2::s reference))
                 (:instance s03-a-valid-reference-head-has-a-plan-exactly-while-its-budget-is-positive
                            (reference (mv-nth 0 (acl2::ts-cycle pins edge rom reference)))))
           :in-theory (union-theories '(s03-synchronized-head-clocks-p s03-head-budget-and-score-count-correct-p
                                        posp (:e equal) (:e binary-+) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
