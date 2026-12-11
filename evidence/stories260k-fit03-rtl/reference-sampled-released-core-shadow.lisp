(in-package "ACL2")
(include-book "reference-sampled-normalization-marked-shadow"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-normalization-cache-shadow"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-core-service-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(make-event
  (let* ((sampled-next '(mv-nth 0 (ts-cycle pins edge rom sampled)))
         (step '(mv-nth 0 (ts-core-clock rom sampled)))
         (greedy-next '(mv-nth 0 (tp-engine rom greedy)))
         (cache '(m5d-cache-shadow-step rom greedy shadow dirty))
         (fields '(:age :index :owner :ram :tape :txn :plan))
         (projections (loop$ for field in fields collect
                        `(:instance s03-an-uncancelled-reference-core-clock-matches-the-released-service-clock
                                    (s sampled) (field ,field)))))
    `(progn
       (local (defthmd s03-a-released-service-clock-has-the-same-core-and-plan-as-the-reference-engine-clock
         (implies (and (equal (car pins) 1) (not (tp-get :tx sampled))
                       (consp (tp-get :plan sampled)) (not (s03-sampled-reference-receives-clear-p sampled)))
           (and (equal (s03-reference-core-data ,sampled-next) (s03-reference-core-data ,step))
                (equal (tp-get :plan ,sampled-next) (tp-get :plan ,step))))
         :hints (("Goal"
                  :use (,@projections)
                  :in-theory (union-theories '(s03-reference-core-data (:e member-equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-released-service-clock-preserves-the-paired-core-shadow-and-its-marked-normalization-invariant
         (implies (and (s03-sampled-core-fresh-shadow-p rom sampled greedy tail shadow dirty)
                       (equal (car pins) 1) (not (tp-get :tx sampled)) (consp (tp-get :plan sampled))
                       (not (s03-sampled-reference-receives-clear-p sampled))
                       (subsetp-equal dirty *m5d-head-writes*)
                       (s03-marked-normalization-lanes-are-clean-p marks dirty))
           (and (s03-sampled-core-fresh-shadow-p rom ,sampled-next ,greedy-next tail (car ,cache) (cadr ,cache))
                (subsetp-equal (cadr ,cache) *m5d-head-writes*)
                (s03-marked-normalization-lanes-are-clean-p
                  (s03-reference-clock-scratch-marks rom sampled marks) (cadr ,cache))))
         :hints (("Goal"
                  :use (s03-a-released-service-clock-has-the-same-core-and-plan-as-the-reference-engine-clock
                        stories260k-fit03-an-active-sampled-reference-clock-keeps-the-fresh-canonical-core-shadow
                        stories260k-fit03-marked-normalization-lanes-are-clean-after-every-aligned-reference-clock
                        (:instance s03-a-core-clock-can-only-remove-keys-from-the-numerical-cache-disagreement-set
                                   (greedy greedy)))
                  :in-theory (union-theories '(s03-sampled-core-fresh-shadow-p s03-reference-core-matches-p)
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
