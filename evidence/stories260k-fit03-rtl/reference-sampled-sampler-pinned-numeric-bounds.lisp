(in-package "ACL2")
(include-book "reference-sampled-sampler-accumulator-bounds"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-equal-reference-sampler-data-gives-the-same-bound-on-each-row
  (implies (and (s03-reference-sampler-bank-bounds-p a)
                (equal (tp-get :rows b) (tp-get :rows a))
                (equal (tp-get :maximum b) (tp-get :maximum a))
                (equal (tp-get :phase b) (tp-get :phase a))
                (equal (tp-get :row b) (tp-get :row a)))
    (s03-reference-sampler-bank-bounds-p b))
  :hints (("Goal"
           :expand ((s03-reference-sampler-bank-bounds-p b))
           :use ((:instance s03-reference-sampler-bank-bounds-p-necc
                            (sampled a) (probe (s03-reference-sampler-bank-bounds-p-witness b))))
           :in-theory (union-theories '(s03-reference-sampler-logit-address-p ts-row)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-equal-reference-accumulator-fields-give-the-same-sampler-accumulator-bounds
  (implies (and (equal (tp-get :phase b) (tp-get :phase a))
                (equal (tp-get :row b) (tp-get :row a))
                (equal (tp-get :prefix b) (tp-get :prefix a))
                (equal (tp-get :total b) (tp-get :total a)))
    (and (equal (s03-reference-sampler-mass-accumulator-bounded-p b)
                (s03-reference-sampler-mass-accumulator-bounded-p a))
         (equal (s03-reference-sampler-cdf-accumulator-bounded-p b)
                (s03-reference-sampler-cdf-accumulator-bounded-p a))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-sampler-mass-accumulator-bounded-p
                                        s03-reference-sampler-cdf-accumulator-bounded-p)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (let* ((local '(mv-nth 0 (ts-sample-clock rom sampled)))
         (next '(mv-nth 0 (ts-cycle pins edge rom sampled)))
         (fields '(:phase :row :rows :maximum :total :prefix))
         (transport (loop$ for field in fields collect
                      `(:instance s03-the-released-reference-pin-sampler-data-is-the-actual-local-sampler-result
                                  (s sampled) (field ,field)))))
    `(defthmd s03-the-released-reference-pin-preserves-the-bank-and-accumulator-bounds-during-sampling
       (let ((phase (tp-get :phase sampled)))
         (implies (and (equal (car pins) 1) (not (tp-get :tx sampled)) (not (tp-get :plan sampled))
                       (not (s03-sampled-reference-receives-clear-p sampled))
                       (s03-reference-sampler-timing-ready-p sampled)
                       (s03-reference-sampler-bank-bounds-p sampled)
                       (s03-reference-sampler-mass-accumulator-bounded-p sampled)
                       (s03-reference-sampler-cdf-accumulator-bounded-p sampled)
                       (implies (equal phase :sum)
                         (and (natp (tp-get :mass sampled)) (<= (tp-get :mass sampled) #x40000000)))
                       (implies (equal phase :cross)
                         (and (natp (tp-get :row-data sampled)) (<= (tp-get :row-data sampled) #x40000000))))
           (and (s03-reference-sampler-bank-bounds-p ,next)
                (s03-reference-sampler-mass-accumulator-bounded-p ,next)
                (s03-reference-sampler-cdf-accumulator-bounded-p ,next))))
       :hints (("Goal"
                :use (,@transport
                      s03-the-reference-sampler-retains-bounded-scores-and-masses-as-it-replaces-each-row
                      s03-sampler-accumulators-remain-bounded-at-each-local-reference-sampler-clock
                      (:instance s03-equal-reference-sampler-data-gives-the-same-bound-on-each-row (a ,local) (b ,next))
                      (:instance s03-equal-reference-accumulator-fields-give-the-same-sampler-accumulator-bounds
                                 (a ,local) (b ,next)))
                :in-theory (union-theories '(s03-reference-sampler-timing-ready-p member-equal (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
