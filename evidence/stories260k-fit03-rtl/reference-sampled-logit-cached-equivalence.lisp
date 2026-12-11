(in-package "ACL2")
(include-book "reference-sampled-head-clear-and-logits"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-head-cache-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defconst *s03-head-other-scratch-keys*
  (list (m5d-key '(:ss)) (m5d-key '(:den)) (m5d-key '(:a))
        (m5d-key '(:best)) (m5d-key '(:winner))))

(defconst *s03-normalized-head-difference-keys*
  (append *s03-head-other-scratch-keys* *s03-logit-row-keys*))

(local (defund s03-the-logit-computation-plan (pos)
  (list (s03-reference-head-clear-block pos) (s03-reference-head-logit-block pos))))

(local (defthmd s03-the-clear-and-mac-read-before-write-check-is-independent-of-position
  (and (m5d-canonicalizable (s03-the-logit-computation-plan pos))
       (equal (m5d-canonical-plan (s03-the-logit-computation-plan pos))
              (s03-the-logit-computation-plan 0)))
  :hints (("Goal"
           :in-theory (enable s03-the-logit-computation-plan s03-reference-head-clear-block
                              s03-reference-head-logit-block tp-head tp-rms tp-block)))))

(local (defthmd s03-the-clear-and-mac-plan-reads-clean-data-and-overwrites-all-512-logits
  (equal (m5d-plan-transfer (s03-the-logit-computation-plan pos)
                            *s03-normalized-head-difference-keys*)
         (cons t *s03-head-other-scratch-keys*))
  :hints (("Goal"
           :use (s03-the-clear-and-mac-read-before-write-check-is-independent-of-position
                 (:instance m5d-canonical-transfer
                            (plan (s03-the-logit-computation-plan pos))
                            (dirty *s03-normalized-head-difference-keys*)))
           :in-theory (union-theories '((:e s03-the-logit-computation-plan)
                                        (:e m5d-plan-transfer) (:e equal))
                                      (theory 'minimal-theory))))))

(defthmd stories260k-fit03-head-clear-and-mac-remove-every-possible-logit-difference-from-cached-inference
  (let* ((plan (list (s03-reference-head-clear-block pos) (s03-reference-head-logit-block pos))))
    (implies (m5d-agree *s03-normalized-head-difference-keys* actual canonical)
      (m5d-agree *s03-head-other-scratch-keys*
                 (tp-run-plan plan actual rom tape) (tp-run-plan plan canonical rom tape))))
  :hints (("Goal"
           :use (s03-the-clear-and-mac-plan-reads-clean-data-and-overwrites-all-512-logits
                 (:instance m5d-checked-plan-transfer
                            (dirty *s03-normalized-head-difference-keys*)
                            (plan (s03-the-logit-computation-plan pos)) (a actual) (b canonical)))
           :in-theory (union-theories '(s03-the-logit-computation-plan car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-a-logit-row-is-not-a-scalar-head-scratch-key
  (not (member-equal (m5d-key (list :logit row)) *s03-head-other-scratch-keys*))
  :hints (("Goal"
           :in-theory (enable m5d-key last butlast take)
           :do-not-induct t))))

(local (defthmd s03-head-scratch-agreement-gives-identical-score-vectors
  (implies (m5d-agree *s03-head-other-scratch-keys* actual canonical)
    (equal (ts-read-logits count actual rom tape) (ts-read-logits count canonical rom tape)))
  :hints (("Goal"
           :induct (ts-read-logits count actual rom tape)
           :in-theory (union-theories '(ts-read-logits s03-a-logit-row-is-not-a-scalar-head-scratch-key)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use ((:instance m5d-equal-read
                            (dirty *s03-head-other-scratch-keys*)
                            (addr (list :logit (- 512 count))) (a actual) (b canonical)))))))

(defthmd stories260k-fit03-the-cached-and-canonical-normalized-ram-produce-the-identical-512-scores
  (implies (m5d-agree *s03-normalized-head-difference-keys* actual canonical)
    (equal (s03-reference-final-head-score-vector rom pos actual tape)
           (s03-reference-final-head-score-vector rom pos canonical tape)))
  :hints (("Goal"
           :use (stories260k-fit03-head-clear-and-mac-remove-every-possible-logit-difference-from-cached-inference
                 (:instance s03-head-scratch-agreement-gives-identical-score-vectors
                            (count 512)
                            (actual (tp-run-plan (s03-the-logit-computation-plan pos) actual rom tape))
                            (canonical (tp-run-plan (s03-the-logit-computation-plan pos) canonical rom tape))))
           :in-theory (union-theories '(s03-reference-final-head-score-vector s03-the-logit-computation-plan)
                                      (theory 'minimal-theory))
           :do-not-induct t)))
