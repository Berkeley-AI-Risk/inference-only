(in-package "ACL2")
(include-book "reference-sampled-logit-clear-canonical"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-logit-clean-inputs"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-head-score-vector-binding"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-zero-plus-a-reference-position-preserves-that-position
  (implies (natp pos) (equal (+ 0 pos) pos))))

(make-event
  (let* ((tape '(tp-get :tape sampled))
         (normalized '(s03-fresh-model-before-final-normalization rom (tp-get :tape sampled)))
         (scores `(s03-reference-final-head-score-vector rom pos (tp-get :ram sampled) ,tape))
         (fresh `(ts-read-logits 512 (tp-run-plan (take 6 (tp-head pos)) ,normalized rom ,tape) rom ,tape))
         (base `((s03-sampled-core-fresh-shadow-p rom sampled greedy tail shadow dirty)
                 (equal (m5d-reference-cursor greedy) (m5d-logical-cursor (list 1 0 98 0 0 0 0 0 pos pos)))
                 (natp pos) (< pos 128) (equal (len ,tape) (1+ pos))
                 (subsetp-equal dirty *m5d-head-writes*)
                 (s03-marked-normalization-lanes-are-clean-p marks dirty)
                 (s03-reference-scratch-plan-ready-p
                   (list (s03-reference-head-clear-block pos) (s03-reference-head-logit-block pos)) 0 marks))))
    `(progn
       (defthmd stories260k-fit03-the-reached-normalization-handoff-uses-all-512-fresh-scores-on-a-cached-request
         (implies (and ,@base)
           (equal ,scores ,fresh))
         :hints (("Goal"
                  :use (stories260k-fit03-the-logit-clear-boundary-has-the-canonical-fresh-normalized-state
                        stories260k-fit03-the-ready-logit-clear-state-agrees-with-the-canonical-shadow-on-all-head-inputs
                        (:instance stories260k-fit03-the-cached-and-canonical-normalized-ram-produce-the-identical-512-scores
                                   (actual (tp-get :ram sampled)) (canonical shadow) (tape ,tape))
                        (:instance s03-the-final-reference-score-vector-from-the-normalized-ram-is-the-staged-fresh-head-vector
                                   (ram ,normalized) (tape ,tape)))
                  :in-theory (theory 'minimal-theory)
                  :do-not-induct t)))
       (defthm stories260k-fit03-the-cached-head-scores-select-the-same-token-and-rng-state-as-fresh-seeded-inference
         (implies (and ,@base)
           (equal (ts-sample ,scores (car (car (tp-get :exp rom))) rng)
                  (ts-fresh-sample rom ,tape rng)))
         :hints (("Goal"
                  :use (stories260k-fit03-the-reached-normalization-handoff-uses-all-512-fresh-scores-on-a-cached-request
                        (:instance stories260k-fit03-the-fresh-sample-uses-all-512-logits-from-the-staged-reference-head
                                   (tape ,tape)))
                  :in-theory (union-theories '(natp default-+-1 default-+-2 fold-consts-in-+
                                               s03-zero-plus-a-reference-position-preserves-that-position
                                               (:e unary--) (:e binary-+))
                                             (theory 'minimal-theory))
                  :do-not-induct t))
         :rule-classes nil))))
