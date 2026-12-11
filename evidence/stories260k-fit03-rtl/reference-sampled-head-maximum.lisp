(in-package "ACL2")
(include-book "reference-sampled-head-score-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-reference-maximum-is-always-an-integer
  (integerp (ts-maximum scores))
  :hints (("Goal" :induct (ts-maximum scores) :in-theory (enable ts-maximum max ifix)))
  :rule-classes :type-prescription))

(local (defthmd s03-taking-one-more-score-appends-exactly-that-score
  (implies (natp count)
    (equal (take (1+ count) scores) (append (take count scores) (list (nth count scores)))))
  :hints (("Goal" :induct (take count scores) :in-theory (enable take nth)))))

(local (defthmd s03-appending-one-score-extends-a-nonempty-reference-maximum
  (implies (consp scores)
    (equal (ts-maximum (append scores (list word)))
           (max (ifix word) (ts-maximum scores))))
  :hints (("Goal"
           :induct (ts-maximum scores)
           :in-theory (enable ts-maximum max s03-the-reference-maximum-is-always-an-integer)))))

(local (defthmd s03-the-prefix-is-nonempty-exactly-when-the-coordinate-is-positive
  (equal (consp (take count scores)) (not (zp count)))
  :hints (("Goal" :expand ((take count scores))))))

(local (defthmd s03-the-single-score-prefix-has-that-score-as-maximum
  (equal (ts-maximum (take 1 scores)) (ifix (nth 0 scores)))
  :hints (("Goal" :in-theory (enable take ts-maximum nth)))))

(local (defthmd s03-the-next-reference-logit-extends-the-maximum-by-one-row
  (implies (natp count)
    (equal (ts-maximum (take (1+ count) scores))
           (if (zp count) (ifix (nth count scores))
             (max (ifix (nth count scores)) (ts-maximum (take count scores))))))
  :hints (("Goal"
           :use (s03-taking-one-more-score-appends-exactly-that-score
                 s03-the-prefix-is-nonempty-exactly-when-the-coordinate-is-positive
                 s03-the-single-score-prefix-has-that-score-as-maximum
                 (:instance s03-appending-one-score-extends-a-nonempty-reference-maximum
                            (scores (take count scores)) (word (nth count scores))))
           :in-theory (e/d (zp natp) (take ts-maximum nth max))
           :do-not-induct t))))

(local (defthmd s03-an-ordered-logit-pin-updates-the-exact-reference-score-prefix-maximum
  (let* ((txn (tp-get :txn sampled))
         (index (cadr (nth 2 txn)))
         (value (nth 3 txn))
         (next (mv-nth 0 (ts-cycle pins edge rom sampled))))
    (implies (and (equal (car pins) 1) (not (tp-get :tx sampled)) (consp (tp-get :plan sampled))
                  (not (s03-sampled-reference-receives-clear-p sampled))
                  (s03-reference-retiring-logit-p sampled)
                  (unsigned-byte-p 9 index) (equal value (nth index scores))
                  (signed-byte-p 40 value)
                  (implies (posp index) (equal (tp-get :maximum sampled) (ts-maximum (take index scores)))))
      (equal (tp-get :maximum next) (ts-maximum (take (1+ index) scores)))))
  :hints (("Goal"
           :use ((:instance s03-an-uncancelled-sampled-service-pin-reports-and-stores-the-retiring-logit
                            (probe (cadr (nth 2 (tp-get :txn sampled)))))
                 (:instance s03-the-next-reference-logit-extends-the-maximum-by-one-row
                            (count (cadr (nth 2 (tp-get :txn sampled))))))
           :in-theory (e/d (unsigned-byte-p signed-byte-p integer-range-p ifix s03-the-reference-maximum-is-always-an-integer)
                           (ts-cycle tp-get ts-maximum nth take max))
           :do-not-induct t))))

(defthmd s03-the-completed-reference-head-pin-history-saves-the-exact-maximum-of-the-512-logits
  (let ((next (s03-sampled-reference-after-pins pins edge rom sampled)))
    (implies (and (s03-reference-logit-retirement-history-p pins edge rom sampled count scores)
                  (implies (posp count) (equal (tp-get :maximum sampled) (ts-maximum (take count scores)))))
      (equal (tp-get :maximum next) (ts-maximum (take 512 scores)))))
  :hints (("Goal"
           :induct (s03-reference-logit-retirement-history-p pins edge rom sampled count scores)
           :in-theory (union-theories '(s03-reference-logit-retirement-history-p s03-sampled-reference-after-pins
                                        unsigned-byte-p integer-range-p posp
                                        (:e equal) (:e consp) (:e endp) (:e expt))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/6"
           :use ((:instance s03-released-sampled-service-pins-without-a-retiring-logit-retain-the-physical-sampler-model-fields
                            (pins (car pins)))))
          ("Subgoal *1/2"
           :use ((:instance s03-an-ordered-logit-pin-updates-the-exact-reference-score-prefix-maximum (pins (car pins)))))))
