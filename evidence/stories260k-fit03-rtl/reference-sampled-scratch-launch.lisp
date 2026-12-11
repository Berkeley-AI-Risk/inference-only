(in-package "ACL2")
(include-book "reference-sampled-scratch-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-core-correspondence"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-removing-a-plan-suffix-cannot-introduce-an-undefined-scratch-read
  (implies (car (s14-cold-plan (append prefix suffix) marks))
    (car (s14-cold-plan prefix marks)))
  :hints (("Goal"
           :induct (s14-cold-plan prefix marks)
           :in-theory (e/d (s14-cold-plan) (tp-count s14-cold-block))))))

(local (defthmd s03-a-proper-prefix-of-a-positive-plan-has-only-positive-blocks
  (implies (and (true-listp prefix) (m5d-positive-blocks (append prefix suffix)))
    (m5d-positive-blocks prefix))
  :hints (("Goal"
           :induct (len prefix)
           :in-theory (e/d (m5d-positive-blocks) (tp-count))))))

(local (defthmd s03-the-generated-sampled-plan-is-a-proper-list
  (true-listp (ts-core-plan start tape))
  :hints (("Goal" :in-theory (enable ts-core-plan butlast)))))

(local (defthmd s03-a-positive-cold-verified-plan-is-ready-at-index-zero
  (implies (and (m5d-positive-blocks plan) (car (s14-cold-plan plan marks)))
    (s03-reference-scratch-plan-ready-p plan 0 marks))
  :hints (("Goal"
           :cases ((consp plan))
           :expand ((s14-cold-plan plan marks) (m5d-positive-blocks plan))
           :in-theory (e/d (s03-reference-scratch-plan-ready-p)
                           (s14-cold-plan m5d-positive-blocks tp-count s14-cold-block))
           :do-not-induct t))))

(defthm stories260k-fit03-every-accepted-sampled-suffix-plan-is-ready-at-its-first-clock-with-no-old-scratch
  (implies (and (natp start) (< start (len tape)) (<= (len tape) 128))
    (s03-reference-scratch-plan-ready-p (ts-core-plan start tape) 0 nil))
  :hints (("Goal"
           :use (stories260k-fit03-reference-step-uses-the-greedy-plan-up-to-its-selection-blocks
                 s03-the-generated-sampled-plan-is-a-proper-list
                 (:instance s14-every-nonempty-original-plan-reads-ordinary-scratch-only-after-it-writes-it
                            (count (- (len tape) start)))
                 (:instance m5d-generated-plan-contains-only-live-blocks
                            (pos start) (n (- (len tape) start)))
                 (:instance s03-removing-a-plan-suffix-cannot-introduce-an-undefined-scratch-read
                            (prefix (ts-core-plan start tape)) (suffix (s03-reference-greedy-tail start tape)) (marks nil))
                 (:instance s03-a-proper-prefix-of-a-positive-plan-has-only-positive-blocks
                            (prefix (ts-core-plan start tape)) (suffix (s03-reference-greedy-tail start tape)))
                 (:instance s03-a-positive-cold-verified-plan-is-ready-at-index-zero
                            (plan (ts-core-plan start tape)) (marks nil)))
           :in-theory (e/d (posp nfix)
                           (tp-plan ts-core-plan s14-cold-plan m5d-positive-blocks s03-reference-greedy-tail
                            s03-reference-scratch-plan-ready-p append))
           :do-not-induct t))
  :rule-classes nil)

(local (defthmd s03-setting-a-launch-field-updates-only-that-field
  (equal (tp-get field (tp-set key value engine))
         (if (equal field key) value (tp-get field engine)))
  :hints (("Goal" :induct (put-assoc-equal key value engine)
           :in-theory (enable tp-set tp-get put-assoc-equal)))))

(local (defthmd s03-the-plan-start-sets-the-plan-index-and-age
  (and (equal (tp-get :plan (m5d-start-engine plan owner engine)) plan)
       (equal (tp-get :index (m5d-start-engine plan owner engine)) 0)
       (equal (tp-get :age (m5d-start-engine plan owner engine)) 0))
  :hints (("Goal"
           :in-theory (union-theories '(m5d-start-engine s03-setting-a-launch-field-updates-only-that-field
                                        (:e equal))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-an-accepted-sampled-launch-initializes-scratch-readiness-and-the-transaction-clock
  (let ((started (m5d-start-engine (ts-core-plan start tape) owner engine)))
    (implies (and (natp start) (< start (len tape)) (<= (len tape) 128))
      (and (s03-scratch-state-ready-p started nil)
           (s03-sampled-latched-transaction-matches-p rom started))))
  :hints (("Goal"
           :use (stories260k-fit03-every-accepted-sampled-suffix-plan-is-ready-at-its-first-clock-with-no-old-scratch
                 (:instance s03-the-plan-start-sets-the-plan-index-and-age (plan (ts-core-plan start tape))))
           :in-theory (union-theories '(s03-scratch-state-ready-p s03-sampled-latched-transaction-matches-p
                                        (:e zp) (:e nfix))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
