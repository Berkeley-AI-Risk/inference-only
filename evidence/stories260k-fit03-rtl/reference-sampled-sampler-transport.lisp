(in-package "ACL2")
(include-book "reference-sampled-active-dispatch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-reference-field-update-keeps-other-sampler-fields
  (equal (tp-get field (tp-set key value sampled))
         (if (equal field key) value (tp-get field sampled)))
  :hints (("Goal"
           :induct (put-assoc-equal key value sampled)
           :in-theory (enable tp-get tp-set put-assoc-equal)))))

(local (defthmd s03-transport-writes-commute-with-the-sampler-result-for-nontransport-fields
  (implies (and (member-equal transport-field '(:rx :partial :wait))
                (not (member-equal field '(:rx :partial :wait))))
    (equal (tp-get field (mv-nth 0 (ts-sample-clock rom (tp-set transport-field value s))))
           (tp-get field (mv-nth 0 (ts-sample-clock rom s)))))
  :hints (("Goal"
           :cases ((equal transport-field :rx) (equal transport-field :partial))
           :in-theory (union-theories '(ts-sample-clock ts-update ts-write-row ts-row tp-reply
                                        s03-reference-field-update-keeps-other-sampler-fields
                                        member-equal mv-nth car-cons cdr-cons
                                        (:e equal) (:e endp) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-released-reference-pin-sampler-data-is-the-actual-local-sampler-result
  (implies (and (equal (car pins) 1) (not (tp-get :tx s)) (not (tp-get :plan s))
                (tp-get :phase s) (not (s03-sampled-reference-receives-clear-p s))
                (not (member-equal field '(:rx :partial :wait))))
    (equal (tp-get field (mv-nth 0 (ts-cycle pins edge rom s)))
           (tp-get field (mv-nth 0 (ts-sample-clock rom s)))))
  :hints (("Goal"
           :in-theory (union-theories '(ts-cycle ts-update s03-sampled-reference-receives-clear-p
                                        s03-active-reference-dispatch-performs-the-sampler-clock-unless-clear-wins
                                        s03-reference-field-update-keeps-other-sampler-fields
                                        s03-transport-writes-commute-with-the-sampler-result-for-nontransport-fields
                                        member-equal car-cons cdr-cons (:e equal) (:e eql) (:e endp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
