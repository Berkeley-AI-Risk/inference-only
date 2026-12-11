(in-package "ACL2")
(include-book "reference-core-correspondence"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-fresh-cache-path/reference-fresh-cache-path" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/append" :dir :system))
(include-book "std/util/bstar" :dir :system)

(defund s03-sampled-core-fresh-shadow-p (rom sampled greedy tail shadow dirty)
  (and (consp tail)
       (s03-reference-core-matches-p sampled greedy tail)
       (m5d-engine-valid rom greedy)
       (m5d-cache-shadow-p greedy shadow dirty)
       (m5d-canonical-prefix-p rom greedy shadow)))

(local (defthmd s03-setting-a-reference-field-preserves-the-other-projections
  (equal (tp-get key (tp-set old value model))
         (if (equal key old) value (tp-get key model)))
  :hints (("Goal" :induct (put-assoc-equal old value model)
           :in-theory (enable tp-get tp-set)))))

(local (defthmd s03-a-generated-greedy-core-plan-opens-with-a-valid-first-clock
  (m5d-engine-valid rom (m5d-start-engine (tp-plan start count) owner idle))
  :hints (("Goal"
           :use ((:instance m5d-generated-plan-contains-only-live-blocks (pos start) (n count)))
           :expand ((m5d-positive-blocks (tp-plan start count)))
           :in-theory (union-theories '(m5d-start-engine m5d-engine-valid tp-slot
                                        s03-setting-a-reference-field-preserves-the-other-projections
                                        posp (:e natp) (:e nfix) (:e zp) (:e <) (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-two-block-tail-is-nonempty
  (implies (equal (len tail) 2) (consp tail))
  :hints (("Goal" :in-theory (enable len)))))

(local (defthmd s03-the-natural-cache-count-is-already-normalized
  (equal (nfix (nfix count)) (nfix count))))

(defthm stories260k-fit03-a-sampled-launch-from-valid-cached-memory-opens-a-fresh-canonical-core-shadow
  (b* ((tape (tp-get :tape idle))
       (start (nfix (tp-get :cached idle)))
       (plan (tp-plan start (- (len tape) start)))
       (sampled (m5d-start-engine (ts-core-plan start tape) owner idle))
       (greedy (m5d-start-engine plan owner idle))
       (tail (s03-reference-greedy-tail start tape))
       (shadow (m5d-prefix-ram rom (take start tape))))
    (implies (m5d-idle-numerical-p idle rom)
      (s03-sampled-core-fresh-shadow-p rom sampled greedy tail shadow *m5d-head-writes*)))
  :hints (("Goal"
           :use ((:instance m5d-an-original-step-starts-with-a-fresh-reference-shadow (s idle))
                 (:instance m5d-cached-acceptance-begins-at-the-fresh-canonical-block (s idle))
                 (:instance s03-a-generated-greedy-core-plan-opens-with-a-valid-first-clock
                            (start (nfix (tp-get :cached idle))) (count (- (len (tp-get :tape idle)) (nfix (tp-get :cached idle)))))
                 (:instance stories260k-fit03-reference-step-uses-the-greedy-plan-up-to-its-selection-blocks
                            (start (nfix (tp-get :cached idle))) (tape (tp-get :tape idle))))
           :in-theory (union-theories '(s03-sampled-core-fresh-shadow-p s03-reference-core-matches-p s03-reference-core-data
                                        m5d-idle-numerical-p m5d-start-engine s03-a-two-block-tail-is-nonempty
                                        s03-the-natural-cache-count-is-already-normalized
                                        s03-setting-a-reference-field-preserves-the-other-projections (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)

(defthm stories260k-fit03-an-active-sampled-reference-clock-keeps-the-fresh-canonical-core-shadow
  (b* (((mv next events commit) (ts-core-clock rom sampled))
       ((mv greedy-next prior-events prior-commit) (tp-engine rom greedy))
       (cache (m5d-cache-shadow-step rom greedy shadow dirty)))
    (implies (and (s03-sampled-core-fresh-shadow-p rom sampled greedy tail shadow dirty)
                  (consp (tp-get :plan sampled)))
      (and (s03-sampled-core-fresh-shadow-p rom next greedy-next tail (car cache) (cadr cache))
           (equal (s03-reference-core-events events) prior-events)
           (not commit) (not prior-commit))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-reference-sampled-core-follows-the-greedy-core-until-the-sampler (greedy-tail tail))
                 (:instance m5d-pipeline-numerical-step (s greedy))
                 (:instance m5d-original-engine-and-fresh-cache-shadow-remain-aligned-at-every-active-clock (s greedy))
                 (:instance m5d-canonical-shadow-preserves-exact-prefix-on-a-live-clock (s greedy)))
           :in-theory (e/d (s03-sampled-core-fresh-shadow-p s03-reference-core-matches-p)
                           (ts-core-clock tp-engine tp-transaction tp-get tp-plan m5d-inflight
                            m5d-engine-valid m5d-cache-shadow-p m5d-canonical-prefix-p m5d-cache-shadow-step))
           :do-not-induct t))
  :rule-classes nil)

(defthm stories260k-fit03-the-active-sampled-reference-transaction-uses-its-fresh-canonical-model-prefix
  (b* ((tape (tp-get :tape sampled)) (index (tp-get :index sampled))
       (block (m5d-canonical-active-block greedy))
       (full (tp-plan 0 (len tape)))
       (decoded (tp-decode (car (tp-get :plan sampled)) index)))
    (implies (and (s03-sampled-core-fresh-shadow-p rom sampled greedy tail shadow dirty)
                  (consp (tp-get :plan sampled)))
      (equal (tp-transaction decoded (tp-get :ram sampled) rom tape)
             (tp-transaction (tp-decode (nth block full) index)
               (m5d-fresh-block-prefix-ram rom tape full block index) rom tape))))
  :hints (("Goal"
           :use ((:instance m5d-original-active-inflight-transaction-is-the-fresh-prefix-transaction (s greedy))
                 (:instance m5d-canonical-prefix-head-is-the-current-literal-block (s greedy)))
           :in-theory (e/d (s03-sampled-core-fresh-shadow-p s03-reference-core-matches-p s03-reference-core-data
                            m5d-canonical-prefix-p m5d-inflight m5d-engine-valid)
                           (tp-get tp-plan tp-transaction tp-decode m5d-cache-shadow-p m5d-fresh-block-prefix-ram))
           :do-not-induct t))
  :rule-classes nil)
