(in-package "ACL2")
(include-book "reference-sampled-core-service-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-reference-score-field-projection-of-an-update
  (equal (tp-get field (tp-set key value sampled))
         (if (equal field key) value (tp-get field sampled)))
  :hints (("Goal"
           :induct (put-assoc-equal key value sampled)
           :in-theory (enable tp-get tp-set put-assoc-equal)))))

(defthmd s03-recording-a-completed-reference-logit-stores-one-score-and-updates-the-signed-maximum
  (let ((next (ts-score index value sampled)))
    (and (equal (ts-row probe next)
                (if (equal probe index) (ifix value) (ts-row probe sampled)))
         (equal (tp-get :maximum next)
                (if (zp index) value (max value (ifix (tp-get :maximum sampled)))))
         (equal (tp-get :phase next)
                (if (equal index 511) :read-score (tp-get :phase sampled)))
         (equal (tp-get :row next)
                (if (equal index 511) 0 (tp-get :row sampled)))
         (equal (tp-get :total next)
                (if (equal index 511) 0 (tp-get :total sampled)))))
  :hints (("Goal"
           :in-theory (union-theories '(ts-score ts-write-row ts-row ts-update
                                        s03-reference-score-field-projection-of-an-update
                                        car-cons cdr-cons (:e endp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defund s03-reference-retiring-logit-p (sampled)
  (let ((txn (tp-get :txn sampled))
        (decoded (tp-decode (car (tp-get :plan sampled)) (nfix (tp-get :index sampled)))))
    (and (equal (nfix (tp-get :age sampled)) 7)
         (equal (car txn) :mac)
         (equal (car (nth 2 txn)) :logit)
         (equal (tp-get 'j (cadr decoded)) 63))))

(defthmd s03-the-reference-core-reports-and-stores-each-retiring-logit-in-its-own-row
  (let* ((txn (tp-get :txn sampled))
         (dst (nth 2 txn))
         (index (cadr dst))
         (value (nth 3 txn))
         (owner (tp-get :owner sampled))
         (next (mv-nth 0 (ts-core-clock rom sampled))))
    (implies (s03-reference-retiring-logit-p sampled)
      (and (equal (mv-nth 1 (ts-core-clock rom sampled))
                  (list (list :write owner dst value)
                        (list :score-store owner index value)
                        (list :score-maximum owner index value
                              (tp-get :maximum next))))
           (equal (ts-row probe next)
                  (if (equal probe index) (ifix value) (ts-row probe sampled)))
           (equal (tp-get :maximum next)
                  (if (zp index) value (max value (ifix (tp-get :maximum sampled)))))
           (implies (equal index 511)
             (and (equal (tp-get :phase next) :read-score)
                  (equal (tp-get :row next) 0)
                  (equal (tp-get :total next) 0))))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-retiring-logit-p ts-core-clock
                                        ts-score ts-write-row ts-row ts-update
                                        s03-reference-score-field-projection-of-an-update
                                        mv-nth car-cons cdr-cons cons-equal
                                        (:e tp-slot) (:e endp) (:e zp) (:e nfix)
                                        (:e member-equal) (:e equal) binary-append)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-an-uncancelled-sampled-service-pin-reports-and-stores-the-retiring-logit
  (let* ((txn (tp-get :txn sampled))
         (dst (nth 2 txn))
         (index (cadr dst))
         (value (nth 3 txn))
         (owner (tp-get :owner sampled))
         (next (mv-nth 0 (ts-cycle pins edge rom sampled))))
    (implies (and (equal (car pins) 1) (not (tp-get :tx sampled)) (consp (tp-get :plan sampled))
                  (not (s03-sampled-reference-receives-clear-p sampled))
                  (s03-reference-retiring-logit-p sampled))
      (and (equal (mv-nth 1 (ts-cycle pins edge rom sampled))
                  (list (list :write owner dst value)
                        (list :score-store owner index value)
                        (list :score-maximum owner index value
                              (tp-get :maximum next))))
           (equal (ts-row probe next)
                  (if (equal probe index) (ifix value) (ts-row probe sampled)))
           (equal (tp-get :maximum next)
                  (if (zp index) value (max value (ifix (tp-get :maximum sampled)))))
           (implies (equal index 511)
             (and (equal (tp-get :phase next) :read-score)
                  (equal (tp-get :row next) 0)
                  (equal (tp-get :total next) 0))))))
  :hints (("Goal"
           :use (s03-the-reference-core-reports-and-stores-each-retiring-logit-in-its-own-row
                 (:instance s03-an-uncancelled-reference-core-clock-matches-the-released-service-clock (s sampled) (field :rows))
                 (:instance s03-an-uncancelled-reference-core-clock-matches-the-released-service-clock (s sampled) (field :maximum))
                 (:instance s03-an-uncancelled-reference-core-clock-matches-the-released-service-clock (s sampled) (field :phase))
                 (:instance s03-an-uncancelled-reference-core-clock-matches-the-released-service-clock (s sampled) (field :row))
                 (:instance s03-an-uncancelled-reference-core-clock-matches-the-released-service-clock (s sampled) (field :total)))
           :in-theory (union-theories '(ts-row (:e equal) (:e member-equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-reference-core-clocks-without-a-retiring-logit-leave-the-sampler-bank-and-maximum-in-place
  (let ((next (mv-nth 0 (ts-core-clock rom sampled))))
    (implies (not (s03-reference-retiring-logit-p sampled))
      (and (equal (tp-get :rows next) (tp-get :rows sampled))
           (equal (tp-get :maximum next) (tp-get :maximum sampled))
           (equal (tp-get :phase next) (tp-get :phase sampled))
           (equal (tp-get :row next) (tp-get :row sampled))
           (equal (tp-get :total next) (tp-get :total sampled)))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-retiring-logit-p ts-core-clock
                                        ts-score ts-write-row ts-update tp-slot
                                        s03-reference-score-field-projection-of-an-update
                                        member-equal mv-nth car-cons cdr-cons
                                        (:e endp) (:e zp) (:e nfix) (:e equal) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-released-sampled-service-pins-without-a-retiring-logit-retain-the-physical-sampler-model-fields
  (let ((next (mv-nth 0 (ts-cycle pins edge rom sampled))))
    (implies (and (equal (car pins) 1) (not (tp-get :tx sampled)) (consp (tp-get :plan sampled))
                  (not (s03-sampled-reference-receives-clear-p sampled))
                  (not (s03-reference-retiring-logit-p sampled)))
      (and (equal (tp-get :rows next) (tp-get :rows sampled))
           (equal (tp-get :maximum next) (tp-get :maximum sampled))
           (equal (tp-get :phase next) (tp-get :phase sampled))
           (equal (tp-get :row next) (tp-get :row sampled))
           (equal (tp-get :total next) (tp-get :total sampled)))))
  :hints (("Goal"
           :use (s03-reference-core-clocks-without-a-retiring-logit-leave-the-sampler-bank-and-maximum-in-place
                 (:instance s03-an-uncancelled-reference-core-clock-matches-the-released-service-clock (s sampled) (field :rows))
                 (:instance s03-an-uncancelled-reference-core-clock-matches-the-released-service-clock (s sampled) (field :maximum))
                 (:instance s03-an-uncancelled-reference-core-clock-matches-the-released-service-clock (s sampled) (field :phase))
                 (:instance s03-an-uncancelled-reference-core-clock-matches-the-released-service-clock (s sampled) (field :row))
                 (:instance s03-an-uncancelled-reference-core-clock-matches-the-released-service-clock (s sampled) (field :total)))
           :in-theory (union-theories '((:e equal) (:e member-equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
