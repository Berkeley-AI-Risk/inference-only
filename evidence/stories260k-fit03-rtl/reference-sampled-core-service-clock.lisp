(in-package "ACL2")
(include-book "reference-sampled-active-dispatch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-a-reference-field-update-preserves-all-other-fields
  (equal (tp-get field (tp-set key value s))
         (if (equal field key) value (tp-get field s)))
  :hints (("Goal" :induct (put-assoc-equal key value s)
           :in-theory (enable tp-set tp-get)))))

(defthmd s03-sampled-core-clock-events-and-nontransport-fields-ignore-one-transport-update
  (implies (and (member-equal key '(:rx :partial :wait))
                (not (member-equal field '(:rx :partial :wait))))
    (and (equal (mv-nth 1 (ts-core-clock rom (tp-set key value s))) (mv-nth 1 (ts-core-clock rom s)))
         (equal (mv-nth 2 (ts-core-clock rom (tp-set key value s))) (mv-nth 2 (ts-core-clock rom s)))
         (equal (tp-get field (mv-nth 0 (ts-core-clock rom (tp-set key value s))))
                (tp-get field (mv-nth 0 (ts-core-clock rom s))))))
  :hints (("Goal"
           :cases ((equal key :rx) (equal key :partial))
           :in-theory (union-theories '(ts-core-clock ts-score ts-write-row ts-update
                                        member-equal mv-nth car-cons cdr-cons cons-equal
                                        s03-a-reference-field-update-preserves-all-other-fields
                                        (:e endp) (:e equal) (:e zp) (:e binary-+) (:e binary-append))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-active-reference-dispatch-performs-the-core-clock-unless-clear-wins
  (implies (and (tp-get :plan s) (not (s03-sampled-reference-clear-frame-p packet)))
    (equal (ts-dispatch rom packet edge s) (ts-core-clock rom s)))
  :hints (("Goal"
           :in-theory (union-theories '(ts-dispatch s03-sampled-reference-clear-frame-p (:e equal) (:e eql))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s03-an-uncancelled-reference-core-clock-matches-the-released-service-clock
  (implies (and (equal (car pins) 1) (not (tp-get :tx s)) (consp (tp-get :plan s))
                (not (s03-sampled-reference-receives-clear-p s))
                (not (member-equal field '(:rx :partial :wait))))
    (and (equal (mv-nth 1 (ts-cycle pins edge rom s)) (mv-nth 1 (ts-core-clock rom s)))
         (equal (mv-nth 2 (ts-cycle pins edge rom s)) (mv-nth 2 (ts-core-clock rom s)))
         (equal (tp-get field (mv-nth 0 (ts-cycle pins edge rom s)))
                (tp-get field (mv-nth 0 (ts-core-clock rom s))))))
  :hints (("Goal"
           :in-theory (union-theories '(ts-cycle ts-update s03-sampled-reference-receives-clear-p
                                        s03-active-reference-dispatch-performs-the-core-clock-unless-clear-wins
                                        s03-sampled-core-clock-events-and-nontransport-fields-ignore-one-transport-update
                                        s03-a-reference-field-update-preserves-all-other-fields
                                        endp car-cons cdr-cons (:e member-equal) (:e equal) (:e eql))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-the-reference-core-clock-keeps-the-current-uart-transmit-state-and-makes-no-sample-commit
  (and (equal (tp-get :tx (mv-nth 0 (ts-core-clock rom s))) (tp-get :tx s))
       (equal (mv-nth 2 (ts-core-clock rom s)) nil))
  :hints (("Goal"
           :in-theory (union-theories '(ts-core-clock ts-score ts-write-row ts-update
                                        s03-a-reference-field-update-preserves-all-other-fields
                                        mv-nth car-cons cdr-cons (:e equal) (:e endp) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-an-uncancelled-active-reference-core-clock-leaves-the-service-transmitter-idle-and-makes-no-commit
  (implies (and (equal (car pins) 1) (not (tp-get :tx s)) (consp (tp-get :plan s))
                (not (s03-sampled-reference-receives-clear-p s)))
    (and (equal (tp-get :tx (mv-nth 0 (ts-cycle pins edge rom s))) nil)
         (equal (mv-nth 2 (ts-cycle pins edge rom s)) nil)))
  :hints (("Goal"
           :use (s03-the-reference-core-clock-keeps-the-current-uart-transmit-state-and-makes-no-sample-commit
                 (:instance s03-an-uncancelled-reference-core-clock-matches-the-released-service-clock (field :tx)))
           :in-theory (union-theories '((:e member-equal) (:e equal)) (theory 'minimal-theory))
           :do-not-induct t)))
