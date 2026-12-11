(in-package "ACL2")
(include-book "reference-sampled-active-dispatch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defund s03-sampled-reference-receives-step-p (sampled)
  (mv-let (frame parsed-partial parsed-age)
    (ts-parse (nth 6 (tp-get :rx sampled)) (tp-get :partial sampled) (tp-get :wait sampled))
    (declare (ignore parsed-partial parsed-age))
    (and (consp frame)
         (not (eql (cadr frame) 3))
         (eql (tp-kind frame) 1)
         (eql (tp-token frame) 0))))

(local (defthmd s03-updating-a-reference-field-keeps-distinct-fields
  (equal (tp-get key (tp-set field value s))
         (if (equal key field) value (tp-get key s)))
  :hints (("Goal" :induct (put-assoc-equal field value s)
           :in-theory (enable tp-get tp-set put-assoc-equal)))))

(local (defthmd s03-a-complete-reference-frame-leaves-no-partial-packet-or-deadline
  (mv-let (frame next age-next) (ts-parse byte partial age)
    (implies (consp frame) (and (equal next nil) (equal age-next 0))))
  :hints (("Goal"
           :in-theory (union-theories '(ts-parse (:e consp) (:e equal) (:e eq) (:e eql)
                                        mv-nth car-cons cdr-cons (:e zp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-a-released-idle-step-starts-the-cached-suffix-without-a-reply-or-commit
  (let* ((tape (tp-get :tape sampled))
         (rx (tp-rx (cadr pins) (tp-get :rx sampled)))
         (parsed (ts-update (list :partial nil :wait 0) (tp-set :rx rx sampled)))
         (plan (ts-core-plan (tp-get :cached sampled) tape)))
    (implies (and (equal (car pins) 1)
                  (not (tp-get :tx sampled))
                  (not (tp-get :plan sampled))
                  (not (tp-get :phase sampled))
                  (consp tape) (<= (len tape) *tp-context*)
                  (s03-sampled-reference-receives-step-p sampled))
      (equal (ts-cycle pins edge rom sampled)
             (mv (ts-update (list :plan plan :index 0 :age 0 :owner edge) parsed) nil nil))))
  :hints (("Goal"
           :use ((:instance s03-a-complete-reference-frame-leaves-no-partial-packet-or-deadline
                            (byte (nth 6 (tp-get :rx sampled)))
                            (partial (tp-get :partial sampled)) (age (tp-get :wait sampled))))
           :in-theory (union-theories '(ts-cycle ts-dispatch ts-update
                                        s03-sampled-reference-receives-step-p
                                        s03-updating-a-reference-field-keeps-distinct-fields
                                        car-cons cdr-cons (:e equal) (:e eql) (:e eq) (:e endp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
