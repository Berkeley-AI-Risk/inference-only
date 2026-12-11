(in-package "ACL2")
(include-book "reference-sampled-head-score-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun-sk s03-reference-head-score-prefix-p (count scores sampled)
  (forall probe
    (implies (and (natp probe) (< probe count))
      (let ((word (ts-row probe sampled)))
        (and (equal word (nth probe scores))
             (signed-byte-p 40 word)
             (<= word (tp-get :maximum sampled))))))
  :rewrite :direct)

(local (defthmd s03-the-signed-logit-fits-in-the-reference-accumulator
  (implies (signed-byte-p 40 word) (equal (ifix word) word))
  :hints (("Goal" :in-theory (enable signed-byte-p integer-range-p ifix)))))

(local (defthmd s03-max-of-the-completed-logit-and-previous-maximum-bounds-both
  (implies (and (integerp maximum) (signed-byte-p 40 value))
    (and (<= maximum (max value (ifix maximum)))
         (<= value (max value (ifix maximum)))))
  :hints (("Goal" :in-theory (enable ifix max signed-byte-p integer-range-p)))))

(local (defthmd s03-an-ordered-logit-retirement-keeps-each-signed-row-up-to-the-new-frontier
  (let* ((txn (tp-get :txn sampled))
         (index (cadr (nth 2 txn)))
         (value (nth 3 txn))
         (next (mv-nth 0 (ts-cycle pins edge rom sampled))))
    (implies (and (equal (car pins) 1) (not (tp-get :tx sampled)) (consp (tp-get :plan sampled))
                  (not (s03-sampled-reference-receives-clear-p sampled))
                  (s03-reference-retiring-logit-p sampled)
                  (unsigned-byte-p 9 index)
                  (equal value (nth index scores))
                  (signed-byte-p 40 value)
                  (implies (posp index) (integerp (tp-get :maximum sampled)))
                  (s03-reference-head-score-prefix-p index scores sampled)
                  (natp probe) (< probe (1+ index)))
      (and (equal (ts-row probe next) (nth probe scores))
           (signed-byte-p 40 (ts-row probe next))
           (<= (ts-row probe next) (tp-get :maximum next))
           (integerp (tp-get :maximum next)))))
  :hints (("Goal"
           :use (s03-an-uncancelled-sampled-service-pin-reports-and-stores-the-retiring-logit
                 (:instance s03-reference-head-score-prefix-p-necc (count (cadr (nth 2 (tp-get :txn sampled)))))
                 (:instance s03-the-signed-logit-fits-in-the-reference-accumulator (word (nth 3 (tp-get :txn sampled))))
                 (:instance s03-max-of-the-completed-logit-and-previous-maximum-bounds-both
                            (value (nth 3 (tp-get :txn sampled))) (maximum (tp-get :maximum sampled))))
           :cases ((equal probe (cadr (nth 2 (tp-get :txn sampled)))))
           :in-theory (e/d (unsigned-byte-p integer-range-p signed-byte-p max ifix)
                           (ts-cycle ts-row tp-get nth s03-reference-retiring-logit-p
                            s03-reference-head-score-prefix-p s03-reference-head-score-prefix-p-necc))
           :do-not-induct t))))

(defthmd s03-an-ordered-reference-logit-retirement-extends-the-correct-signed-prefix
  (let* ((txn (tp-get :txn sampled))
         (index (cadr (nth 2 txn)))
         (value (nth 3 txn))
         (next (mv-nth 0 (ts-cycle pins edge rom sampled))))
    (implies (and (equal (car pins) 1) (not (tp-get :tx sampled)) (consp (tp-get :plan sampled))
                  (not (s03-sampled-reference-receives-clear-p sampled))
                  (s03-reference-retiring-logit-p sampled)
                  (unsigned-byte-p 9 index)
                  (equal value (nth index scores))
                  (signed-byte-p 40 value)
                  (implies (posp index) (integerp (tp-get :maximum sampled)))
                  (s03-reference-head-score-prefix-p index scores sampled))
      (and (s03-reference-head-score-prefix-p (1+ index) scores next)
           (integerp (tp-get :maximum next)))))
  :hints (("Goal"
           :expand ((s03-reference-head-score-prefix-p
                      (1+ (cadr (nth 2 (tp-get :txn sampled)))) scores (mv-nth 0 (ts-cycle pins edge rom sampled))))
           :use ((:instance s03-an-ordered-logit-retirement-keeps-each-signed-row-up-to-the-new-frontier
                            (probe (s03-reference-head-score-prefix-p-witness
                                     (1+ (cadr (nth 2 (tp-get :txn sampled)))) scores (mv-nth 0 (ts-cycle pins edge rom sampled)))))
                 (:instance s03-an-ordered-logit-retirement-keeps-each-signed-row-up-to-the-new-frontier
                            (probe (cadr (nth 2 (tp-get :txn sampled))))))
           :in-theory (union-theories '(unsigned-byte-p integer-range-p natp (:e expt) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-reference-service-pins-before-the-next-retirement-retain-the-checked-score-prefix
  (let ((next (mv-nth 0 (ts-cycle pins edge rom sampled))))
    (implies (and (equal (car pins) 1) (not (tp-get :tx sampled)) (consp (tp-get :plan sampled))
                  (not (s03-sampled-reference-receives-clear-p sampled))
                  (not (s03-reference-retiring-logit-p sampled))
                  (s03-reference-head-score-prefix-p count scores sampled))
      (and (s03-reference-head-score-prefix-p count scores next)
           (equal (tp-get :maximum next) (tp-get :maximum sampled)))))
  :hints (("Goal"
           :expand ((s03-reference-head-score-prefix-p count scores (mv-nth 0 (ts-cycle pins edge rom sampled))))
           :use (s03-released-sampled-service-pins-without-a-retiring-logit-retain-the-physical-sampler-model-fields
                 (:instance s03-reference-head-score-prefix-p-necc
                            (probe (s03-reference-head-score-prefix-p-witness
                                     count scores (mv-nth 0 (ts-cycle pins edge rom sampled))))))
           :in-theory (union-theories '(ts-row (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
